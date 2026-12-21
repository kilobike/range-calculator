#!/usr/bin/env python3
"""Build the route map's background data (docs/basemap.json) from Natural Earth.

Natural Earth is public domain: https://www.naturalearthdata.com/
Download these 1:10m layers as GeoJSON into one folder, for example from
https://github.com/nvkelso/natural-earth-vector/tree/master/geojson :

  ne_10m_roads, ne_10m_urban_areas, ne_10m_lakes, ne_10m_lakes_europe,
  ne_10m_rivers_lake_centerlines, ne_10m_rivers_europe,
  ne_10m_admin_0_boundary_lines_land, ne_10m_coastline,
  ne_10m_populated_places

Then run:

  python3 tools/build-basemap.py NE_FOLDER docs/basemap.json

Every feature inside the box is kept and clipped to it, simplified with
Douglas-Peucker (SIMPLIFY degrees, about 200 m) and rounded to 3 decimals
(about 100 m). Output layers:
  urban, lakes          closed rings  [[lon, lat], ...]
  rivers, roads, borders lines        [[lon, lat], ...]
  ferries               lines, the roads layer's "Ferry Route" features
  coast                 lines, sea coastlines (lake shores are in lakes)
  places                [lat, lon, name, population], largest first

Town names are in the local language when it is written in Latin script
(Milano, Praha, Genève), otherwise in English (Tunis). Natural Earth has
name fields for some languages; for the others (Czech, Slovak, ...) the
name comes from Wikidata and is cached in tools/place-names.json, so later
builds work offline. Delete that file to fetch the names again.
"""
import json
import os
import re
import sys
import urllib.parse
import urllib.request

# Germany, Czechia, Austria, Switzerland and Italy, with their border areas
BOX = (5.0, 36.5, 19.0, 55.4)  # west, south, east, north (degrees)
ROUND = 3
SIMPLIFY = 0.0025


def simplify(pts, tol=SIMPLIFY):
    """Douglas-Peucker on [lon, lat] points."""
    if len(pts) < 3:
        return pts
    keep = [False] * len(pts)
    keep[0] = keep[-1] = True
    stack = [(0, len(pts) - 1)]
    while stack:
        a, b = stack.pop()
        (ax, ay), (bx, by) = pts[a], pts[b]
        dx, dy = bx - ax, by - ay
        n = (dx * dx + dy * dy) ** 0.5
        md, mi = 0.0, -1
        for i in range(a + 1, b):
            px, py = pts[i]
            d = abs(dy * px - dx * py + bx * ay - by * ax) / n if n else ((px - ax) ** 2 + (py - ay) ** 2) ** 0.5
            if d > md:
                md, mi = d, i
        if md > tol:
            keep[mi] = True
            stack += [(a, mi), (mi, b)]
    return [p for p, k in zip(pts, keep) if k]


def simplify_ring(ring, tol=SIMPLIFY):
    """Split a closed ring at its point farthest from the start, simplify both halves."""
    if len(ring) < 4:
        return ring
    a = ring[0]
    far = max(range(len(ring)), key=lambda i: (ring[i][0] - a[0]) ** 2 + (ring[i][1] - a[1]) ** 2)
    return simplify(ring[: far + 1], tol)[:-1] + simplify(ring[far:] + [ring[0]], tol)[:-1]


def r(p):
    return [round(p[0], ROUND), round(p[1], ROUND)]


def dedupe(pts):
    out = []
    for p in pts:
        if not out or out[-1] != p:
            out.append(p)
    return out


def clip_line(line, box):
    """Clip a polyline to the box; returns a list of pieces (Liang-Barsky per segment)."""
    x0, y0, x1, y1 = box
    pieces, cur = [], []
    for a, b in zip(line, line[1:]):
        dx, dy = b[0] - a[0], b[1] - a[1]
        t0, t1, ok = 0.0, 1.0, True
        for p, q in ((-dx, a[0] - x0), (dx, x1 - a[0]), (-dy, a[1] - y0), (dy, y1 - a[1])):
            if p == 0:
                if q < 0:
                    ok = False
                    break
            else:
                t = q / p
                if p < 0:
                    t0 = max(t0, t)
                else:
                    t1 = min(t1, t)
        if not ok or t0 > t1:
            if cur:
                pieces.append(cur)
                cur = []
            continue
        s = [a[0] + t0 * dx, a[1] + t0 * dy]
        e = [a[0] + t1 * dx, a[1] + t1 * dy]
        if not cur:
            cur = [s]
        elif cur[-1] != s:
            pieces.append(cur)
            cur = [s]
        cur.append(e)
        if t1 < 1:
            pieces.append(cur)
            cur = []
    if cur:
        pieces.append(cur)
    return pieces


def clip_ring(ring, box):
    """Clip a polygon ring to the box (Sutherland-Hodgman)."""
    x0, y0, x1, y1 = box
    edges = (
        (lambda p: p[0] >= x0, lambda a, b: [x0, a[1] + (b[1] - a[1]) * (x0 - a[0]) / (b[0] - a[0])]),
        (lambda p: p[0] <= x1, lambda a, b: [x1, a[1] + (b[1] - a[1]) * (x1 - a[0]) / (b[0] - a[0])]),
        (lambda p: p[1] >= y0, lambda a, b: [a[0] + (b[0] - a[0]) * (y0 - a[1]) / (b[1] - a[1]), y0]),
        (lambda p: p[1] <= y1, lambda a, b: [a[0] + (b[0] - a[0]) * (y1 - a[1]) / (b[1] - a[1]), y1]),
    )
    pts = ring
    for inside, cut in edges:
        if not pts:
            break
        out = []
        for i, cpt in enumerate(pts):
            prev = pts[i - 1]
            if inside(cpt):
                if not inside(prev):
                    out.append(cut(prev, cpt))
                out.append(cpt)
            elif inside(prev):
                out.append(cut(prev, cpt))
        pts = out
    return pts


def lines_of(geom):
    t, c = geom["type"], geom["coordinates"]
    if t == "LineString":
        return [c]
    if t == "MultiLineString":
        return c
    return []


def rings_of(geom):
    """Outer rings only; holes are too small to matter at this scale."""
    t, c = geom["type"], geom["coordinates"]
    if t == "Polygon":
        return [c[0]]
    if t == "MultiPolygon":
        return [poly[0] for poly in c]
    return []


def load(folder, name):
    with open(os.path.join(folder, name + ".geojson"), encoding="utf-8") as f:
        return [ft for ft in json.load(f)["features"] if ft.get("geometry")]


def line_layer(folder, names, box, keep=lambda props: True):
    out = []
    for ft in (ft for name in names for ft in load(folder, name) if keep(ft["properties"])):
        for line in lines_of(ft["geometry"]):
            for piece in clip_line([p[:2] for p in line], box):
                q = dedupe([r(p) for p in simplify(piece)])
                if len(q) > 1:
                    out.append(q)
    return out


def ring_layer(folder, names, box):
    out = []
    for ft in (ft for name in names for ft in load(folder, name)):
        for ring in rings_of(ft["geometry"]):
            q = dedupe([r(p) for p in simplify_ring(clip_ring([p[:2] for p in ring], box))])
            if len(q) > 2:
                out.append(q)
    return out


# Local language per country (ISO 3166 alpha-2). "en" = English, for other scripts.
LANG = {
    "DE": "de", "AT": "de", "LI": "de",
    "IT": "it", "SM": "it", "VA": "it",
    "FR": "fr", "MC": "fr", "LU": "fr",
    "NL": "nl", "PL": "pl", "HU": "hu",
    "CZ": "cs", "SK": "sk", "SI": "sl", "HR": "hr", "BA": "bs", "DK": "da",
    "TN": "en", "DZ": "en",
}
# Switzerland and Belgium: language by canton or region (Natural Earth ADM1NAME)
REGION_LANG = {
    "CH": {"Genève": "fr", "Vaud": "fr", "Neuchâtel": "fr", "Jura": "fr",
           "Fribourg": "fr", "Valais": "fr", "Ticino": "it"},
    "BE": {"Limburg": "nl", "Antwerpen": "nl", "East Flanders": "nl",
           "West Flanders": "nl", "Flemish Brabant": "nl"},
}
REGION_DEFAULT = {"CH": "de", "BE": "fr"}
NE_FIELD = {"de", "it", "fr", "nl", "pl", "hu", "en"}  # languages Natural Earth has as NAME_XX
LATIN = re.compile(r"^[\u0020-\u024F\u1E00-\u1EFF\u2019]+$")  # Basic to Latin Extended Additional
NAMES_CACHE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "place-names.json")


def lang_of(p):
    cc = p["ISO_A2"]
    if cc in REGION_LANG:
        return REGION_LANG[cc].get(p.get("ADM1NAME"), REGION_DEFAULT[cc])
    return LANG.get(cc, "en")


def wikidata_labels(wanted):
    """wanted: {qid: lang}. Returns {qid: label} from the cache, fetching what is missing."""
    cache = {}
    if os.path.exists(NAMES_CACHE):
        with open(NAMES_CACHE, encoding="utf-8") as f:
            cache = json.load(f)
    missing = [q for q, lang in wanted.items() if f"{q}:{lang}" not in cache]
    for i in range(0, len(missing), 50):
        ids = missing[i : i + 50]
        langs = sorted({wanted[q] for q in ids})
        url = "https://www.wikidata.org/w/api.php?" + urllib.parse.urlencode(
            {"action": "wbgetentities", "ids": "|".join(ids), "props": "labels",
             "languages": "|".join(langs), "format": "json"})
        req = urllib.request.Request(url, headers={"User-Agent": "kilobike-basemap-builder/1.0"})
        with urllib.request.urlopen(req, timeout=30) as res:
            ents = json.load(res)["entities"]
        for q in ids:
            label = ents.get(q, {}).get("labels", {}).get(wanted[q], {}).get("value")
            cache[f"{q}:{wanted[q]}"] = label
    if missing:
        with open(NAMES_CACHE, "w", encoding="utf-8") as f:
            json.dump(dict(sorted(cache.items())), f, ensure_ascii=False, indent=0)
    return {q: cache.get(f"{q}:{lang}") for q, lang in wanted.items()}


def places(folder, box):
    x0, y0, x1, y1 = box
    feats = []
    for ft in load(folder, "ne_10m_populated_places"):
        lon, lat = ft["geometry"]["coordinates"][:2]
        if x0 <= lon <= x1 and y0 <= lat <= y1:
            feats.append((lat, lon, ft["properties"]))
    wd = wikidata_labels({p["WIKIDATAID"]: lang_of(p) for _, _, p in feats
                          if lang_of(p) not in NE_FIELD and p.get("WIKIDATAID")})
    out = []
    for lat, lon, p in feats:
        lang = lang_of(p)
        local = p.get("NAME_" + lang.upper()) if lang in NE_FIELD else wd.get(p.get("WIKIDATAID"))
        name = local if local and LATIN.match(local) else (p.get("NAME_EN") or p["NAME"])
        out.append([round(lat, ROUND), round(lon, ROUND), name, int(p["POP_MAX"])])
    out.sort(key=lambda p: -p[3])
    return out


def build(folder, box=BOX):
    return {
        "rivers": line_layer(folder, ["ne_10m_rivers_lake_centerlines", "ne_10m_rivers_europe"], box),
        "lakes": ring_layer(folder, ["ne_10m_lakes", "ne_10m_lakes_europe"], box),
        "borders": line_layer(folder, ["ne_10m_admin_0_boundary_lines_land"], box),
        "coast": line_layer(folder, ["ne_10m_coastline"], box),
        "roads": line_layer(folder, ["ne_10m_roads"], box, lambda p: p.get("type") != "Ferry Route"),
        "ferries": line_layer(folder, ["ne_10m_roads"], box, lambda p: p.get("type") == "Ferry Route"),
        "urban": ring_layer(folder, ["ne_10m_urban_areas"], box),
        "places": places(folder, box),
    }


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    data = build(sys.argv[1])
    with open(sys.argv[2], "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, separators=(",", ":"))
    print(sys.argv[2], {k: len(v) for k, v in data.items()}, os.path.getsize(sys.argv[2]), "bytes")
