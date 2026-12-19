"""Reading packets for the third pass (18 Dec 2026): the declarations, fields and namespaces that an outside review
(rename2/astra-review/remaining-names.tsv) found false or misleading. One item for each declaration (rows of the
review for copies in several projects are joined). Writes packets/j-NN.md, j-NN.keys, j-NN.keymap.tsv (key, release
name) and data/items5.pkl. Removes nothing.   usage: packets5.py [items per packet]"""
import csv, collections, os, pickle, re, sys
W2 = '/home/claude/grh/levent/rename2'; WT = W2 + '/wt'
PER = int(sys.argv[1]) if len(sys.argv) > 1 else 55
R = list(csv.DictReader(open(W2 + '/astra-review/remaining-names.tsv', encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE))
ren = {r['release_name']: r for r in csv.DictReader(open(WT + '/names/renames.tsv', encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE)}
follow12 = {r['release_name']: r for r in csv.DictReader(open(W2 + '/data/scoped-follow.tsv', encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE)}
PRE = {'namespace': 'ns:', 'field': 'field:'}
HOW = {'Dictionary or scoped': 'the dictionary\'s word for this code; nobody has read it against this declaration',
       'Inherited word, kept': 'read on 17 December and kept', 'Machine-made name, kept': 'read on 18 December and kept',
       'Inherited word, renamed': 'chosen by a reader on 17 December', 'Machine-made name, renamed': 'chosen by a reader on 18 December',
       'Follows a renamed declaration': 'made by rule: a machine-made word built on a replaced word, changed to follow it; not read',
       'Project 12: as in the other projects': 'in project 12 it had another word; it was given the word the same declaration has in the other projects, which nobody has read',
       'Read from the source': 'chosen in December by a reader of the source', 'Published statements': 'the spelling of the authors\' published statement',
       'Same word and statement': 'in December: the same word as a declaration with the same statement'}
items = {}
for r in R:
    if r['kind'] in ('local', 'module'): continue
    key = PRE.get(r['kind'], 'decl:') + r['readable_identifier']
    m = re.search(r'/blob/[0-9a-f]+/(projects/.*?\.lean)#L(\d+)(?:-L(\d+))?', r['inherited_source'])
    assert m and os.path.isfile(f'{WT}/{m.group(1)}'), r['inherited_source']
    place = (f'{WT}/{m.group(1)}', int(m.group(2)), int(m.group(3) or m.group(2)))
    it = items.setdefault((key, r['original_identifier']), dict(key=key, release=r['original_identifier'], kind=r['kind'], cur=r['inherited_identifier'], rows=[], places=[]))
    assert it['cur'] == r['inherited_identifier'] and it['kind'] == r['kind'], (key, it['cur'], r['inherited_identifier'])
    it['rows'].append(r); it['places'].append(place)
L = sorted(items.values(), key=lambda i: (i['places'][0][0].split('/src/', 1)[1].rsplit('/', 1)[0], i['places'][0][0], i['places'][0][1]))
assert len({i['key'] for i in L}) == len(L), 'one key, two release names'
def md(n, i):
    r = i['rows'][0]; last = i['cur'].rpartition('.')[2]; sug = {x['suggested_identifier'].rpartition('.')[2] for x in i['rows'] if x['suggested_identifier']}
    o = [f"### {n}. `{last}`  ({i['kind']})", '', f"- key: `{i['key']}`", f"- present qualified name: `{i['cur']}`"]
    for f, a, b in i['places']: o.append(f"- declared in `{f}`, line{'s ' + str(a) + '-' + str(b) if b > a else ' ' + str(a)}")
    o.append(f"- how the present name came about: {HOW.get(r['branch_basis'], r['branch_basis'])}")
    d = ren.get(i['release'])
    if d and d['description']: o.append(f"- the edition's description: {d['description']}")
    if i['release'] in follow12: o.append(f"- in project 12 the same declaration had the word `{follow12[i['release']]['word_in_project_12']}`; the name you decide is for every project")
    for x in i['rows'][:1] + [y for y in i['rows'][1:] if y['reason'] != r['reason']]: o.append(f"- reviewer's objection: {x['reason']}")
    o.append(f"- reviewer's proposal: {', '.join('`' + s + '`' for s in sorted(sug)) if sug else 'none'}" + (f" ({r['action']})" if r['review_group'] in ('Document', 'Clarify') else ''))
    return '\n'.join(o) + '\n'
BRIEF = open(W2 + '/tool/brief5.md', encoding='utf-8').read()
packets = [L[k:k + PER] for k in range(0, len(L), PER)]
if len(packets) > 1 and len(packets[-1]) < PER // 3: packets[-2] += packets.pop()
for pi, pk in enumerate(packets, 1):
    pid = f'j-{pi:02d}'
    for i in pk: i['pid'] = pid
    for ext in ('.md', '.keys', '.keymap.tsv'): assert not os.path.lexists(f'{W2}/packets/{pid}{ext}'), f'{pid}{ext} exists'
    with open(f'{W2}/packets/{pid}.md', 'w', encoding='utf-8') as f:
        f.write(BRIEF.replace('{PID}', pid).replace('{N}', str(len(pk))).replace('{OUT}', f'{W2}/out/{pid}.tsv').replace('{KEYS}', f'{W2}/packets/{pid}.keys'))
        f.write(f'\n## Items ({len(pk)})\n\n' + '\n'.join(md(n, i) for n, i in enumerate(pk, 1)))
    open(f'{W2}/packets/{pid}.keys', 'w', encoding='utf-8').write('\n'.join(i['key'] for i in pk) + '\n')
    open(f'{W2}/packets/{pid}.keymap.tsv', 'w', encoding='utf-8').write(''.join(f"{i['key']}\t{i['release']}\n" for i in pk))
pickle.dump(L, open(W2 + '/data/items5.pkl', 'wb'))
print('items:', len(L), 'from', sum(len(i['rows']) for i in L), 'rows | packets:', len(packets), [len(p) for p in packets])
print('by how the name came about:', collections.Counter(i['rows'][0]['branch_basis'] for i in L).most_common())
