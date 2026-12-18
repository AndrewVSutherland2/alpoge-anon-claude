#!/usr/bin/env python3
"""Check that every source the explorer can ask for is there, is the file of the view that asks for it, and fits it.

The page shows a proof from explorer/data/views/<id>/graph.json.gz; the views are listed in explorer/data/views.json.
For each Lean file of a view the graph gives a hash. The page loads explorer/data/src/<first two characters of the
hash>/<hash>.json.gz, a payload with the identifier links of that file and the path of the Lean file, and reads the
Lean text from that path. A file that several projects hold with identical text has one payload, which names the
copy of the first of those projects (tools/explorer/build_data.py, canonical_path).

This program starts from what the page asks for. For every view of views.json and every file of its graph it checks:

* the view is marked ready, its graph exists and names the view's project, and explorer/data/views/ holds the
  directories of the listed views and no other;
* the payload of the file exists, can be read whole (the complete gzip stream), has the content its name stands for
  (the name is the first 24 hexadecimal digits of the sha256 of the content, and the view asks for it by that name,
  so a payload with a link removed or changed is no longer the one asked for), is JSON, and has the form that
  build_data.py writes for this repository: exactly the fields `path`, `links`, `tg` and `ext`; `tg` a list of
  names, `ext` a list of pairs of names, `links` integers in fours (line, first column, end column, target) with
  the target in one of the two lists. A payload with a `text` field is refused: the page would show that text
  instead of the file;
* the payload's path is a relative path below projects/, written without `.` or `..`, and is
  projects/<a project>/src/<the view's file>.lean;
* the Lean file at that path exists (a link that leads out of projects/ does not count);
* the view's own project has that file, with the same bytes as the file the payload names;
* every link lies within a line of that file: the line exists, and the columns, which count UTF-16 units as the page
  does, satisfy 0 <= first < end <= length of the line.

It also reports how many payloads no view names; the page never asks for those. It does not check that the text at
a link is the name the link leads to, so a file that changed without moving any link out of its line is not noticed
here; tools/check_final.py is what establishes the text of the files. Any failure is reported as a problem and the
program exits with status 1. Before anything else it runs the checks of a payload on fixed examples (selftest below).

usage: check_sources.py <repository root> [--list]      (--list prints the Lean files that are missing)"""
import sys, os, re, gzip, glob, json, hashlib

HASH = re.compile(r'[0-9a-f]{24}')
FIELDS = {'path', 'links', 'tg', 'ext'}


def form_problem(d):
    """None if a decoded payload has the form described above, else what is wrong with it."""
    if not isinstance(d, dict): return 'not an object'
    if set(d) != FIELDS: return 'fields ' + ', '.join(sorted(map(str, d))) + ' instead of ext, links, path, tg'
    if not isinstance(d['path'], str): return 'path is not a string'
    tg, ext, links = d['tg'], d['ext'], d['links']
    if not (isinstance(tg, list) and all(isinstance(x, str) for x in tg)): return 'tg is not a list of names'
    if not (isinstance(ext, list) and all(isinstance(x, list) and len(x) == 2 and all(isinstance(y, str) for y in x) for x in ext)):
        return 'ext is not a list of pairs of names'
    if not (isinstance(links, list) and len(links) % 4 == 0 and all(type(x) is int for x in links)): return 'links are not integers in fours'
    if not all(-len(ext) <= t < len(tg) for t in links[3::4]): return 'a link has a target outside the lists'
    return None


def good_path(p):
    return (not os.path.isabs(p) and '\\' not in p and os.path.normpath(p).replace(os.sep, '/') == p
            and p.startswith('projects/') and p.endswith('.lean'))


def lines_of(text):
    """The lines as the page splits them, each with its length in UTF-16 units."""
    if text.endswith('\n'): text = text[:-1]
    return [len(l.encode('utf-16-le')) // 2 for l in text.split('\n')]


def links_fit(links, lengths):
    """Whether every link (line, first column, end column, target) lies within a line; lengths as lines_of gives them."""
    return all(1 <= links[k] <= len(lengths) and 0 <= links[k + 1] < links[k + 2] <= lengths[links[k] - 1] for k in range(0, len(links), 4))


def selftest():
    """Fixed examples for the checks of one payload; an AssertionError stops the program."""
    good = {'path': 'projects/a/src/P/A.lean', 'links': [1, 0, 3, 0, 2, 4, 6, -1], 'tg': ['P.foo'], 'ext': [['Nat', 'Init.Prelude']]}
    assert form_problem(good) is None
    bad = [{**good, 'text': 42}, {**good, 'text': 'theorem other : True := trivial'}, {**good, 'text': None},      # a text beside the path
           {k: v for k, v in good.items() if k != 'ext'}, {**good, 'path': 7}, {**good, 'links': [1, 0, 3]},
           {**good, 'links': [1, 0, 3, 1]}, {**good, 'links': [1, 0, 3, -2]}, {**good, 'links': [1, 0, 3.0, 0]}, {**good, 'links': [1, 0, True, 0]},
           {**good, 'tg': [5]}, {**good, 'ext': [['Nat']]}, {**good, 'ext': 'x'}, [good], 'x', None]
    for d in bad: assert form_problem(d) is not None, d
    for p in ('projects/a/src/P/A.lean',): assert good_path(p)
    for p in ('/etc/passwd', 'projects/a/../../x.lean', 'x.lean', 'projects/a/src/P/A.txt', 'projects\\a\\A.lean', './projects/a/A.lean'): assert not good_path(p), p
    L = lines_of('abc def\n𝒲 x ≤ y\n')                    # 𝒲 is two UTF-16 units
    assert L == [7, 8], L
    assert links_fit([1, 0, 3, 0, 2, 0, 2, 0, 2, 3, 8, 0], L)
    for links in ([0, 0, 3, 0], [3, 0, 1, 0], [1, 0, 8, 0], [1, 3, 3, 0], [1, 4, 3, 0], [1, -1, 3, 0], [2, 0, 9, 0]): assert not links_fit(links, L), links
    assert lines_of('a\r\nb') == [2, 1] and lines_of('') == [0]


def main():
    selftest()
    if len(sys.argv) < 2 or any(a != '--list' for a in sys.argv[2:]): sys.exit(__doc__.strip().split('\n')[-1])
    repo = sys.argv[1]; data = os.path.join(repo, 'explorer', 'data'); problems = [0]

    def problem(*a):
        problems[0] += 1
        if problems[0] <= 40: print('PROBLEM:', *a)

    base = os.path.realpath(os.path.join(repo, 'projects')) + os.sep
    seen = {}
    def source(p):
        """(sha256, line lengths) of the file at a repository path, or None if it is not a file below projects/."""
        if p not in seen:
            q = os.path.join(repo, p); seen[p] = None
            if os.path.isfile(q) and os.path.realpath(q).startswith(base):
                b = open(q, 'rb').read()
                try: seen[p] = (hashlib.sha256(b).hexdigest(), lines_of(b.decode('utf-8')))
                except UnicodeDecodeError: pass
        return seen[p]

    for p in (os.path.join(repo, 'explorer'), data, os.path.join(data, 'src'), os.path.join(data, 'views'), os.path.join(repo, 'projects')):
        if os.path.islink(p): problem('a symbolic link:', p)
    pdir = dict(l.rstrip('\n').split('\t') for l in open(os.path.join(repo, 'tools', 'projects.tsv'), encoding='utf-8') if l.strip())
    views = json.load(open(os.path.join(data, 'views.json'), encoding='utf-8'))
    ids = [v.get('id') for v in views]
    if len(set(ids)) != len(ids): problem('views.json lists a view twice')
    on_disk = sorted(os.listdir(os.path.join(data, 'views')))
    if on_disk != sorted(set(map(str, ids))):
        problem('explorer/data/views/ holds', len(on_disk), 'directories and views.json lists', len(ids), 'views, not the same ones')

    payloads = {}                # hash -> the decoded payload; None if there is none; a string saying why it cannot be used
    def payload(h):
        if h not in payloads:
            f = os.path.join(data, 'src', h[:2], h + '.json.gz'); payloads[h] = None
            if os.path.isfile(f):
                try:
                    with gzip.open(f, 'rb') as g: raw = g.read()
                    # the name of a payload is the first 24 hexadecimal digits of the sha256 of its content
                    # (build_data.py): a payload changed in any way no longer has the content its view asks for
                    if hashlib.sha256(raw).hexdigest()[:24] != h: payloads[h] = 'its content is not the content its name stands for'
                    else:
                        d = json.loads(raw.decode('utf-8')); payloads[h] = form_problem(d) or d
                except (OSError, EOFError, ValueError) as e: payloads[h] = f'cannot be read whole: {type(e).__name__}'
        return payloads[h]

    nfiles = 0; asked = set(); absent = set(); unusable = {}; badpath = set(); notfile = set(); missing = set()
    own_missing = set(); differ = set(); misfit = set(); fits = {}
    for v in views:
        vid = v.get('id'); proj = v.get('project')
        if v.get('ready') is not True: problem('view', vid, 'is not marked ready')
        if proj not in pdir: problem('view', vid, 'names the project', proj, 'which tools/projects.tsv does not list'); continue
        try:
            with gzip.open(os.path.join(data, 'views', str(vid), 'graph.json.gz'), 'rt', encoding='utf-8') as g: graph = json.load(g)
        except (OSError, EOFError, ValueError) as e: problem('view', vid, 'has no readable graph:', type(e).__name__); continue
        if not isinstance(graph, dict) or not isinstance(graph.get('files'), list) or not graph['files']:
            problem('the graph of view', vid, 'lists no file'); continue
        if graph.get('project') != proj: problem('the graph of view', vid, 'names the project', graph.get('project'), 'and views.json', proj)
        for f in graph['files']:
            nfiles += 1
            h = f.get('h') if isinstance(f, dict) else None; rel = f.get('path') if isinstance(f, dict) else None
            if not (isinstance(h, str) and HASH.fullmatch(h)) or not isinstance(rel, str):
                problem('view', vid, 'has a file entry without a path or a hash'); continue
            asked.add(h); own = f'projects/{pdir[proj]}/src/{rel}.lean'; d = payload(h)
            if d is None: absent.add(h); continue
            if isinstance(d, str): unusable[h] = d; continue
            p = d['path']
            if not good_path(p): badpath.add((h, p)); continue
            if not re.fullmatch(r'projects/[^/]+/src/' + re.escape(rel) + r'\.lean', p): notfile.add((vid, rel, p)); continue
            s = source(p); o = source(own)
            if s is None: missing.add(p)
            if o is None: own_missing.add(own)
            elif s is not None and o[0] != s[0]: differ.add((own, p))
            if s is not None:
                if h not in fits: fits[h] = links_fit(d['links'], s[1])
                if not fits[h]: misfit.add((h, p))

    for h in sorted(absent)[:5]: problem('a view asks for the payload', h, 'which does not exist')
    for h, why in sorted(unusable.items())[:5]: problem('the payload', h, 'cannot be used:', why)
    for h, p in sorted(badpath)[:5]: problem('not a Lean file below projects/:', p, 'in the payload', h)
    for vid, rel, p in sorted(notfile)[:5]: problem('view', vid, 'asks for', rel, 'and the payload names', p)
    for own, p in sorted(differ)[:5]: problem(own, 'is not the same text as', p, 'which the payload names')
    for h, p in sorted(misfit)[:5]: problem('a link of the payload', h, 'lies outside its line in', p)
    for group in (absent, unusable, badpath, notfile, differ, misfit): problems[0] += max(0, len(group) - 5)
    problems[0] += len(missing) + len(own_missing - missing)

    def _stop(e): raise e                           # a directory that cannot be listed stops the program
    have = [os.path.join(d, f) for d, ds, fs in os.walk(os.path.join(data, 'src'), onerror=_stop) for f in fs + [x for x in ds if d != os.path.join(data, 'src')]]
    names = {os.path.basename(f)[:-8] for f in have if f.endswith('.json.gz')}
    odd = [f for f in have if not (f.endswith('.json.gz') and HASH.fullmatch(os.path.basename(f)[:-8]) and os.path.basename(os.path.dirname(f)) == os.path.basename(f)[:2])]
    for f in odd[:5]: problem('not a payload in its place:', os.path.relpath(f, repo))
    problems[0] += max(0, len(odd) - 5)

    named = {d['path'] for d in payloads.values() if isinstance(d, dict)}
    print(f'views: {len(views)} | their files: {nfiles} | payloads they ask for: {len(asked)} | absent: {len(absent)}')
    print(f'payloads that cannot be used: {len(unusable)} | paths: not a Lean file below projects/ {len(badpath)} | not the file the view asks for {len(notfile)}')
    print(f'Lean files the payloads name: {len(named)} | missing: {len(missing)}')
    print(f"files missing from the view's own project: {len(own_missing)} | there with a text other than the payload's file: {len(differ)}")
    print(f'payloads with a link outside its line: {len(misfit)}')
    print(f'payloads that no view names: {len(names - asked)} of {len(names)}')
    if '--list' in sys.argv[2:]:
        for p in sorted(missing): print(p)
    print('problems:', problems[0])
    sys.exit(1 if problems[0] or not views else 0)


if __name__ == '__main__':
    main()
