#!/usr/bin/env python3
"""Check that every source file the explorer's data refer to exists in the repository.

Each file of explorer/data/src/ holds the identifier links of one Lean file of one proof's view, and the path of
that file; the page reads the Lean text itself from that path. This program opens every one of them and checks
that its path is a relative path of a Lean file below projects/, written without `.` or `..`, and that the file
exists there (a link that leads out of projects/ does not count). It does not check the links against the text.

usage: check_sources.py <repository root> [--list]      (--list prints the missing files)"""
import sys, os, re, gzip, glob, json

repo = sys.argv[1]
payloads = sorted(glob.glob(os.path.join(repo, 'explorer', 'data', 'src', '*', '*.json.gz')))
paths = {}; bad = 0
for f in payloads:
    with gzip.open(f, 'rt', encoding='utf-8') as g: m = re.match(r'\{\s*"path"\s*:\s*("(?:[^"\\]|\\.)*")', g.read(4000))
    if not m: print('PROBLEM: no path at the head of', f); bad += 1; continue
    path = json.loads(m.group(1))
    if (os.path.isabs(path) or '\\' in path or os.path.normpath(path).replace(os.sep, '/') != path
            or not path.startswith('projects/') or not path.endswith('.lean')):
        print('PROBLEM: not a Lean file below projects/:', path, 'in', f); bad += 1; continue  # the page could not load it
    paths.setdefault(path, []).append(f)
base = os.path.realpath(os.path.join(repo, 'projects')) + os.sep
def present(p):                                     # a file, and not a link that leads out of projects/
    q = os.path.join(repo, p)
    return os.path.isfile(q) and os.path.realpath(q).startswith(base)
missing = sorted(p for p in paths if not present(p))
print(f'source payloads: {len(payloads)} | files they name: {len(paths)} | files that exist: {len(paths) - len(missing)}')
print(f'missing: {len(missing)} files, named by {sum(len(paths[p]) for p in missing)} payloads')
if '--list' in sys.argv[2:]:
    for p in missing: print(p)
sys.exit(1 if missing or bad or not payloads else 0)
