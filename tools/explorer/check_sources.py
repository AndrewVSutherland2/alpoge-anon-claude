#!/usr/bin/env python3
"""Check that every source the explorer can ask for is there, and is the file of the view that asks for it.

The page shows a proof from explorer/data/views/<id>/graph.json.gz; the views are listed in explorer/data/views.json.
For each Lean file of a view the graph gives a hash. The page loads explorer/data/src/<first two characters of the
hash>/<hash>.json.gz, a payload with the identifier links of that file and the path of the Lean file, and reads the
Lean text from that path. A file that several projects hold with identical text has one payload, which names the
copy of the first of those projects (tools/explorer/build_data.py, canonical_path).

This program starts from what the page asks for. For every view of views.json and every file of its graph it checks:

* the view is marked ready, its graph exists and names the view's project, and explorer/data/views/ holds the
  directories of the listed views and no other;
* the payload of the file exists and can be read whole: the complete gzip stream, as JSON, with a path and with
  links in fours whose targets are in its two lists;
* the payload's path is a relative path below projects/, written without `.` or `..`, and is
  projects/<a project>/src/<the view's file>.lean;
* the Lean file at that path exists (a link that leads out of projects/ does not count);
* the view's own project has that file, with the same bytes as the file the payload names.

It also reports how many payloads no view names; the page never asks for those. It does not check the links against
the text. Any failure is reported as a problem and the program exits with status 1.

usage: check_sources.py <repository root> [--list]      (--list prints the Lean files that are missing)"""
import sys, os, re, gzip, glob, json, hashlib

if len(sys.argv) < 2 or any(a != '--list' for a in sys.argv[2:]): sys.exit(__doc__.strip().split('\n')[-1])
repo = sys.argv[1]; data = os.path.join(repo, 'explorer', 'data'); problems = 0
HASH = re.compile(r'[0-9a-f]{24}')


def problem(*a):
    global problems
    problems += 1
    if problems <= 40: print('PROBLEM:', *a)


def good_path(p):
    return (isinstance(p, str) and not os.path.isabs(p) and '\\' not in p and os.path.normpath(p).replace(os.sep, '/') == p
            and p.startswith('projects/') and p.endswith('.lean'))


base = os.path.realpath(os.path.join(repo, 'projects')) + os.sep
_digest = {}
def digest(p):
    """sha256 of the file at a repository path, or None if it is not a file below projects/."""
    if p not in _digest:
        q = os.path.join(repo, p)
        ok = os.path.isfile(q) and os.path.realpath(q).startswith(base)
        _digest[p] = hashlib.sha256(open(q, 'rb').read()).hexdigest() if ok else None
    return _digest[p]


pdir = dict(l.rstrip('\n').split('\t') for l in open(os.path.join(repo, 'tools', 'projects.tsv'), encoding='utf-8') if l.strip())
views = json.load(open(os.path.join(data, 'views.json'), encoding='utf-8'))
ids = [v.get('id') for v in views]
if len(set(ids)) != len(ids): problem('views.json lists a view twice')
on_disk = sorted(os.listdir(os.path.join(data, 'views')))
if on_disk != sorted(set(map(str, ids))): problem('explorer/data/views/ holds', len(on_disk), 'directories and views.json lists', len(ids), 'views, not the same ones')

payload_path = {}                # hash -> the path its payload names; None if there is no payload, False if it cannot be used
def path_of(h):
    """Reads the whole payload, as the page does: the complete gzip stream, as JSON, with a path (or the text itself)
    and the links, in fours, pointing into its two lists of targets."""
    if h not in payload_path:
        f = os.path.join(data, 'src', h[:2], h + '.json.gz'); payload_path[h] = None
        if os.path.isfile(f):
            try:
                with gzip.open(f, 'rt', encoding='utf-8') as g: d = json.load(g)
                links, tg, ext = d['links'], d['tg'], d['ext']
                ok = (isinstance(d, dict) and isinstance(d.get('path'), str) and isinstance(links, list) and len(links) % 4 == 0
                      and isinstance(tg, list) and isinstance(ext, list) and all(isinstance(x, int) for x in links)
                      and all(-len(ext) <= t < len(tg) for t in links[3::4]))
            except (OSError, EOFError, ValueError, KeyError, TypeError) as e: ok = False
            payload_path[h] = d['path'] if ok else False
    return payload_path[h]


nfiles = 0; asked = set(); absent = set(); nopath = set(); badpath = set(); notfile = set(); missing = set(); own_missing = set(); differ = set()
for v in views:
    vid = v.get('id'); proj = v.get('project')
    if v.get('ready') is not True: problem('view', vid, 'is not marked ready')
    if proj not in pdir: problem('view', vid, 'names the project', proj, 'which tools/projects.tsv does not list'); continue
    try:
        with gzip.open(os.path.join(data, 'views', str(vid), 'graph.json.gz'), 'rt', encoding='utf-8') as g: graph = json.load(g)
    except (OSError, ValueError) as e: problem('view', vid, 'has no readable graph:', e); continue
    if graph.get('project') != proj: problem('the graph of view', vid, 'names the project', graph.get('project'), 'and views.json', proj)
    if not graph.get('files'): problem('the graph of view', vid, 'lists no file')
    for f in graph.get('files', []):
        nfiles += 1; h = f.get('h'); rel = f.get('path')
        if not (isinstance(h, str) and HASH.fullmatch(h)) or not isinstance(rel, str): problem('view', vid, 'has a file entry without a path or a hash:', f); continue
        asked.add(h); own = f'projects/{pdir[proj]}/src/{rel}.lean'; p = path_of(h)
        if p is None: absent.add(h); continue
        if p is False: nopath.add(h); continue
        if not good_path(p): badpath.add((h, p)); continue
        if not re.fullmatch(r'projects/[^/]+/src/' + re.escape(rel) + r'\.lean', p): notfile.add((vid, rel, p)); continue
        if digest(p) is None: missing.add(p)
        if digest(own) is None: own_missing.add(own)
        elif digest(p) is not None and digest(own) != digest(p): differ.add((own, p))

for h in sorted(absent)[:5]: problem('a view asks for the payload', h, 'which does not exist')
for h in sorted(nopath)[:5]: problem('the payload', h, 'cannot be read whole, or has no path or links that do not fit')
for h, p in sorted(badpath)[:5]: problem('not a Lean file below projects/:', p, 'in the payload', h)
for vid, rel, p in sorted(notfile)[:5]: problem('view', vid, 'asks for', rel, 'and the payload names', p)
for own, p in sorted(differ)[:5]: problem(own, 'is not the same text as', p, 'which the payload names')
problems += max(0, len(absent) - 5) + max(0, len(nopath) - 5) + max(0, len(badpath) - 5) + max(0, len(notfile) - 5) + max(0, len(differ) - 5)
problems += len(missing) + len(own_missing - missing)

have = glob.glob(os.path.join(data, 'src', '*', '*'))
names = {os.path.basename(f)[:-8] for f in have if f.endswith('.json.gz')}
odd = [f for f in have if not (f.endswith('.json.gz') and HASH.fullmatch(os.path.basename(f)[:-8]) and os.path.basename(os.path.dirname(f)) == os.path.basename(f)[:2])]
for f in odd[:5]: problem('not a payload in its place:', os.path.relpath(f, repo))
problems += max(0, len(odd) - 5)

print(f'views: {len(views)} | their files: {nfiles} | payloads they ask for: {len(asked)} | absent: {len(absent)}')
print(f'payloads that cannot be read whole: {len(nopath)} | paths: not a Lean file below projects/ {len(badpath)} | not the file the view asks for {len(notfile)}')
print(f'Lean files the payloads name: {len({p for p in payload_path.values() if p}) } | missing: {len(missing)}')
print(f"files missing from the view's own project: {len(own_missing)} | there with a text other than the payload's file: {len(differ)}")
print(f'payloads that no view names: {len(names - asked)} of {len(names)}')
if '--list' in sys.argv[2:]:
    for p in sorted(missing): print(p)
print('problems:', problems)
sys.exit(1 if problems or not views else 0)
