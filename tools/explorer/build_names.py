#!/usr/bin/env python3
"""The names chosen in the final renaming, for the explorer's inspector: what each is based on and its description.

usage: build_names.py NAMES DATA      (NAMES = the repository's names/, DATA = explorer/data)

Reads NAMES/renames.tsv and writes DATA/names.json.gz:
  {"d":  {qualified name: [kind, basis, description]}      declarations
   "ns": {namespace: [basis, description]}
   "f":  {structure: [[field or constructor, description], ...]}}
A qualified name can stand on more than one row of the table, for different declarations of the release that now have
one name (names/README.md). If the rows say the same, the entry is as above; if they differ, it is
  {release name: [kind, basis, description], ...}
and the page takes the entry of the declaration it shows, whose release name is in its view. Two namespace rows for
one name must say the same.
The descriptions are editorial summaries, not the authors'; they are shown next to the name and are not in the Lean files."""
import csv, gzip, json, os, sys
NAMES, DATA = sys.argv[1], sys.argv[2]
d, ns, f, rows, seen = {}, {}, {}, {}, set()
for r in csv.DictReader(open(os.path.join(NAMES, 'renames.tsv'), encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE):
    q, k = r['qualified_name'], r['kind']
    if r['release_name'] in seen: sys.exit(f"renames.tsv has two rows for the release name {r['release_name']}")
    seen.add(r['release_name'])
    if k == 'namespace':
        if q in ns and ns[q] != [r['basis'], r['description']]: sys.exit(f'renames.tsv has two different rows for the namespace {q}')
        ns[q] = [r['basis'], r['description']]
    elif k in ('field', 'constructor'): f.setdefault(q.rpartition('.')[0], []).append([q.rpartition('.')[2], r['description']])
    else: rows.setdefault(q, {})[r['release_name']] = [k, r['basis'], r['description']]
several = 0
for q, v in rows.items():
    vals = list(v.values())
    if all(x == vals[0] for x in vals): d[q] = vals[0]
    else: d[q] = v; several += 1
with gzip.open(os.path.join(DATA, 'names.json.gz'), 'wt', encoding='utf-8', compresslevel=9) as o:
    json.dump({'d': d, 'ns': ns, 'f': f}, o, ensure_ascii=False, separators=(',', ':'))
print(f'{len(d)} declarations ({sum(len(v) > 1 for v in rows.values())} names on more than one row, {several} of them with rows that differ), {len(ns)} namespaces, {sum(map(len, f.values()))} fields and constructors of {len(f)} structures; '
      f'{os.path.getsize(os.path.join(DATA, "names.json.gz")) // 1024} KB')
