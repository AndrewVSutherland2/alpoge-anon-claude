"""Merge the readers' decisions (rename2/out/h-*.tsv) into the name map of the final renaming.
Keys of the readers are names in the published tree; the map is keyed by names in the tree before the final renaming,
reached through the release name. Run by remap.sh, in the directory it gives (REMAP_STAGE, see stage.py): with
--no-derived it writes map-pass1.pkl there, for derive.py; without, map-new.pkl (pre, word, local, modmap, kept2,
reason2, ...), decisions.tsv and issues.pkl. It writes nothing if it finds an issue that is not listed in
data/accepted-issues.tsv, and every input is required.   usage (inside remap.sh): merge2.py [--no-derived] [--quiet]"""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool'); sys.path.insert(0, '/home/claude/grh/levent/rename2/tool')
from common import *
from layers import renamer
from stage import stage, need, table, put
if any(a not in ('--no-derived', '--quiet') for a in sys.argv[1:]): sys.exit('usage (inside remap.sh): merge2.py [--no-derived] [--quiet]')
STAGE = stage()
W2 = '/home/claude/grh/levent/rename2'; P3 = '/home/claude/grh/levent/pr3review/mine'
M = load_master(); rel = pickle.load(open(W2 + '/data/relmap.pkl', 'rb'))
ent = pickle.load(open(P3 + '/entities.pkl', 'rb'))
code2word, ev = load_ids()
F = pickle.load(open(WORK + '/data/map-final.pkl', 'rb')); pre = dict(F['pre'])
SCOPED12 = set(pickle.load(open(need(W2 + '/data/scoped12-general.pkl'), 'rb')))   # the words of project 12 (names/scoped.tsv)
R12 = pickle.load(open(need(W2 + '/data/relmap12.pkl'), 'rb'))
final2rel = collections.defaultdict(set)
for x, e in ent.items():
    for fq in e['fq']: final2rel[fq].add(x)
KEYWORDS = set('end at from fun open in with do then else if let have show by match where deriving instance structure class def theorem lemma example namespace section variable universe import export private protected noncomputable partial unsafe mutual calc'.split())
PAD = re.compile(r'(Impl|InProof)$|_\d+$')
twin12 = set()     # project-12 copies of a namespace that has another name in another project
issues = []; stats = collections.Counter(); dec = {}       # base key -> dict
def answers(f, pid, columns):
    """The rows of an answer file, as dicts. A file whose header is not exactly these columns is not applied at all, and
    a row without exactly as many fields is left out; each is an issue, which stops the merge (see the end)."""
    with open(f, encoding='utf-8', newline='') as g: raw = list(csv.reader(g, delimiter='\t', quoting=csv.QUOTE_NONE))
    if not raw or raw[0] != columns: issues.append((pid, 'answers without the right columns', pid, ' '.join(raw[0]) if raw else '')); return []
    rows = []
    for i, r in enumerate(raw[1:], 2):
        if len(r) != len(columns): issues.append((pid, 'malformed answer', r[0] if r and r[0] else f'line {i}', f'line {i}: {len(r)} fields, not {len(columns)}')); continue
        rows.append(dict(zip(columns, r)))
    return rows
VERDICTS = ('ok', 'name', 'description', 'unsure')          # what the second check may answer
ITEMS = 4591                                               # the items read: 2,290 on 17 December and 2,301 on 18 December
# the packets that were given out are the ones that must have come back: a packet without its answers, or answers without
# a packet, is an issue, and no issue passes unless it is listed in data/accepted-issues.tsv (see the end)
exp_h = {os.path.basename(f)[:-len('.keymap.tsv')] for f in glob.glob(W2 + '/packets/h-*.keymap.tsv')}
got_h = {os.path.basename(f)[:-4] for f in glob.glob(W2 + '/out/h-*.tsv')}
for pid in sorted(exp_h - got_h): issues.append((pid, 'a packet has no answers', pid, ''))
for pid in sorted(got_h - exp_h): issues.append((pid, 'answers without a packet', pid, ''))
for f in sorted(W2 + f'/out/{pid}.tsv' for pid in exp_h & got_h):
    pid = os.path.basename(f)[:-4]
    km = dict(l.rstrip('\n').split('\t') if '\t' in l.rstrip('\n') else (l.rstrip('\n'), '') for l in open(f'{W2}/packets/{pid}.keymap.tsv', encoding='utf-8'))
    rows = answers(f, pid, ['key', 'new_name', 'confidence', 'reason'])
    got = collections.Counter(r['key'] for r in rows)
    miss = [k for k in km if k not in got]; extra = [k for k in got if k not in km]; dup = [k for k, c in got.items() if c > 1]
    if miss: issues.append((pid, 'missing keys', len(miss), miss[:3]))
    if extra: issues.append((pid, 'unknown keys', len(extra), extra[:3]))
    if dup: issues.append((pid, 'duplicate keys', len(dup), dup[:3]))
    for r in rows:
        k = r['key']
        if k not in km: continue
        kind, _, name = k.partition(':'); new = (r.get('new_name') or '').strip(); conf = (r.get('confidence') or '').strip(); why = re.sub(r'\s+', ' ', r.get('reason') or '').strip()
        cur = name.rpartition('.')[2]
        if conf not in ('high', 'medium', 'low') or not why: issues.append((pid, 'malformed answer', k, f'confidence {conf!r}, reason of {len(why)} characters')); continue
        if not re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", new): issues.append((pid, 'not an identifier', k, new)); continue
        if new in KEYWORDS: issues.append((pid, 'keyword', k, new)); continue
        if kind == 'field':
            s = name.rpartition('.')[0]; rs = final2rel.get(s, set())
            if len(rs) != 1 or next(iter(rs)) not in rel: issues.append((pid, 'structure not mapped', k, len(rs))); continue
            base = rel[next(iter(rs))] + '.' + cur; relname = next(iter(rs)) + '.<' + cur + '>'
        else:
            rn = km[k]; relname = rn
            if rn.endswith(('@04', '@12')):
                # one namespace with two names: `…@12` is its copy in project 12, `…@04` the one in project 04
                src_ = R12['rel12'] if rn.endswith('@12') else R12['relo']; relname = rn[:-3]
                cands_ = [x for x in src_.get(relname, []) if x.rpartition('.')[2] == cur]
                if len(cands_) != 1: issues.append((pid, 'two-name namespace not resolved', k, src_.get(relname))); continue
                base = cands_[0]
                if rn.endswith('@12'): twin12.add(base)
            elif pid == 'h-39' and rn not in rel and len([x for x in R12['rel12'].get(rn, []) if x.rpartition('.')[2] == cur]) == 1:
                base = [x for x in R12['rel12'][rn] if x.rpartition('.')[2] == cur][0]
            elif rn in rel: base = rel[rn]
            else:
                # not among the declarations indexed in December: the longest known prefix, then the dictionary's words
                cs = rn.split('.'); j = len(cs)
                while j > 0 and '.'.join(cs[:j]) not in rel: j -= 1
                rest = [code2word.get(c, c) for c in cs[j:]]
                base = '.'.join(([rel['.'.join(cs[:j])]] if j else []) + rest)
                stats['mapped through a prefix'] += 1
        if base.rpartition('.')[2] != cur: issues.append((pid, 'word differs between the trees', k, base)); continue
        if cur not in ev and cur not in SCOPED12: issues.append((pid, 'plain word, kept', k, new)); continue
        if base in pre: issues.append((pid, 'already named in December', k, pre[base][0])); continue
        if base in dec: issues.append((pid, 'two rows for one declaration', k, dec[base]['key'])); continue
        if new != cur and PAD.search(new): issues.append((pid, 'padded new name', k, new))
        dec[base] = dict(key=k, kind=kind, cur=cur, new=new, first=new, conf=conf, why=why, pid=pid, release=relname, final=name)
        stats[('kept' if new == cur else 'renamed') + ' ' + kind] += 1
# ---- the second, independent check (out/c-*.tsv: key, verdict, name, description, note)
check = {}; cstats = collections.Counter(); nchk = collections.Counter()      # nchk: second checks applied, by key
bykey0 = {d['key']: b for b, d in dec.items()}
exp_c = {os.path.basename(f)[:-len('.keys')] for f in glob.glob(W2 + '/packets/c-*.keys')}
got_c = {os.path.basename(f)[:-4] for f in glob.glob(W2 + '/out/c-*.tsv')}
for pid in sorted(exp_c - got_c): issues.append((pid, 'a packet has no answers', pid, ''))
for pid in sorted(got_c - exp_c): issues.append((pid, 'answers without a packet', pid, ''))
for f in sorted(W2 + f'/out/{pid}.tsv' for pid in exp_c & got_c):
    pid = os.path.basename(f)[:-4]
    keys = [l.strip() for l in open(f'{W2}/packets/{pid}.keys', encoding='utf-8') if l.strip()]
    rows = answers(f, pid, ['key', 'verdict', 'name', 'description', 'note'])
    got = collections.Counter(r['key'] for r in rows)
    miss = [k for k in keys if k not in got]; extra = [k for k in got if k not in set(keys)]; dup = [k for k, c in got.items() if c > 1]
    if miss: issues.append((pid, 'missing keys', len(miss), miss[:3]))
    if extra: issues.append((pid, 'unknown keys', len(extra), extra[:3]))
    if dup: issues.append((pid, 'duplicate keys', len(dup), dup[:3]))
    for r in rows:
        b = bykey0.get(r['key'])
        if b is None: issues.append((pid, 'unknown key', r['key'], '')); continue
        d = dec[b]; nchk[r['key']] += 1; v = (r.get('verdict') or '').strip(); nm = (r.get('name') or '').strip(); ds = re.sub(r'\s+', ' ', r.get('description') or '').strip()
        # an answer is a verdict the check may give, with the name and the description it stands for: anything less is not a check
        if v not in VERDICTS or not nm or not ds: issues.append((pid, 'malformed answer', r['key'], f'verdict {v!r}, name {nm!r}, description of {len(ds)} characters')); continue
        cstats[v] += 1; d['check'] = v; d['check_pid'] = pid; d['check_note'] = (r.get('note') or '').strip()
        if ds and ds != d['why']: d['why1'] = d['why']; d['why'] = ds; cstats['description changed'] += 1
        if v == 'name' and nm and nm != d['new']:
            if not re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", nm) or nm in KEYWORDS: issues.append((pid, 'second check: not an identifier', r['key'], nm)); continue
            d['new1'] = d['new']; d['new'] = nm; cstats['name changed'] += 1
            cstats['name changed: now kept' if nm == d['cur'] else ('name changed: was kept' if d['new1'] == d['cur'] else 'name changed: other name')] += 1
        elif v == 'name': cstats['verdict name without a different name'] += 1
if cstats: print('second check:', dict(cstats))
# ---- decisions of the orchestrator (data/reconcile2.tsv: key, new_name, note), applied after the readers
rp = W2 + '/data/reconcile2.tsv'
if need(rp):
    bykey = {d['key']: b for b, d in dec.items()}
    for r in table(rp, ['key', 'new_name', 'note']):
        b = bykey.get(r['key'])
        if b is None: issues.append(('reconcile', 'unknown key', r['key'], '')); continue
        dec[b]['was'] = dec[b]['new']; dec[b]['new'] = r['new_name']; dec[b]['pid'] = 'reconciled'; stats['reconciled'] += 1
        if r.get('note'): dec[b]['note'] = r['note']
# ---- descriptions corrected by the orchestrator (data/desc-fixes.tsv: key, description, note); names are untouched
dp = W2 + '/data/desc-fixes.tsv'
if need(dp):
    bykey = {d['key']: b for b, d in dec.items()}
    for r in table(dp, ['key', 'description', 'note']):
        b = bykey.get(r['key'])
        if b is None: issues.append(('desc-fixes', 'unknown key', r['key'], '')); continue
        dec[b]['why0'] = dec[b]['why']; dec[b]['why'] = r['description']; stats['descriptions corrected by hand'] += 1
# ---- the second reading of 18 December (data/reread-changes.tsv: key, new_name, confidence, reason, packet): the 113
# names kept on 17 December that it renamed. Its names entered above, through reconcile2.tsv; its keys are the only
# ones with two second checks, one of the decision of 17 December and one of its own.
REREAD = {r['key']: r for r in table(W2 + '/data/reread-changes.tsv', ['key', 'new_name', 'confidence', 'reason', 'packet'])}
bykey = {d['key']: b for b, d in dec.items()}
for k, r in REREAD.items():
    if k not in bykey: issues.append(('reread', 'unknown key', k, ''))
    if r['confidence'] not in ('high', 'medium', 'low') or not r['reason']: issues.append(('reread', 'malformed answer', k, r['confidence']))
# ---- coverage: the decisions are the items that were read, no fewer, and each has its second check. A packet that is
# gone with its list of keys is found here, where the packets themselves cannot tell.
if len(dec) != ITEMS: issues.append(('merge', 'not the number of items that were read', str(len(dec)), f'expected {ITEMS}'))
for d in dec.values():
    n = nchk[d['key']]; want = 2 if d['key'] in REREAD else 1
    if n == 0: issues.append(('merge', 'decision without a second check', d['key'], ''))
    elif n != want: issues.append(('merge', 'not the number of second checks expected', d['key'], f'{n}, expected {want}'))
# ---- whose confidence: that of the reading whose proposal the final name is. The first reader's confidence stands
# for the first reader's name (kept or new). Where the second reading's name is the final one, its confidence is taken.
# A name set by the second check or by a reconciliation has no reader's stated confidence: `reviewed`.
for d in dec.values():
    if d['new'] == d['first']: stats['confidence: the first reader\'s'] += 1; continue
    rr = REREAD.get(d['key']); d['conf1'] = d['conf']
    if rr and d['new'] == rr['new_name']: d['conf'] = rr['confidence']; stats['confidence: the second reading\'s'] += 1
    else: d['conf'] = 'reviewed'; stats['confidence: none stated (reviewed)'] += 1
    if d['conf'] != d['conf1']: stats['confidence: differs from the first reader\'s'] += 1
# ---- the third review (data/third-pass.tsv, written by third.py from the readers' rows, the second check and the
# decisions taken after it): names that an outside review of the edition found false or misleading, each read again by
# two readers. A row `rename` replaces the name the item has now, whoever gave it; a row `keep` changes nothing for an
# item that already has a decision and records the reading for one that had none. The items that had no decision are
# decisions from here on (their two readings are those of the third review, checked by third.py).
T3 = table(W2 + '/data/third-pass.tsv', ['key', 'release_name', 'kind', 'present_name', 'decision', 'new_name', 'confidence', 'description', 'first_name', 'check',
                                         'check_note', 'reader', 'checker', 'proposal', 'how', 'present_qualified'])
F12 = {r['release_name']: r for r in table(W2 + '/data/scoped-follow.tsv', ['release_name', 'base_name_in_project_12', 'base_name_elsewhere', 'word_in_project_12'])}
third_pre = {}; bykey3 = {d['key']: b for b, d in dec.items()}; third_bases = {}
def resolve3(rn, pub):
    """The name in the tree before the final renaming for a release name; `pub` is the item's name in the published tree.
    A namespace that had two names (one in project 12, one in the other projects) has two such names for one release
    name: the one of the project whose name the key shows is taken, and both keys are rows of the table."""
    if rn in rel: return rel[rn]
    if rn in R12['rel12'] or rn in R12['relo']:
        c12 = 'FourTermSeventhPowers' in pub.split('.'); cands = (R12['rel12'] if c12 else R12['relo']).get(rn, [])
        if len(cands) != 1: return None
        if c12: twin12.add(cands[0])
        return cands[0]
    cs = rn.split('.'); j = len(cs)
    while j > 0 and '.'.join(cs[:j]) not in rel: j -= 1
    return '.'.join(([rel['.'.join(cs[:j])]] if j else []) + [code2word.get(c, c) for c in cs[j:]])
for r in T3:
    k = r['key']; kind, _, name = k.partition(':'); rn = r['release_name']; new = r['new_name']; present = r['present_name']
    if (kind not in ('decl', 'ns', 'field') or r['decision'] not in ('rename', 'keep') or (r['decision'] == 'keep') != (new == present) or r['confidence'] not in ('high', 'medium', 'low', 'reviewed')
            or not re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", new) or new in KEYWORDS or not r['description'] or r['check'] not in ('ok', 'description', 'name', 'unsure')):
        issues.append(('third', 'malformed answer', k, new)); continue
    if k in bykey3: base = bykey3[k]
    elif kind == 'field':                                # the release name is the structure's, then the code of the field
        sr, _, fc = rn.rpartition('.'); sb = resolve3(sr, name.rpartition('.')[0])
        if sb is None: issues.append(('third', 'structure not mapped', k, sr)); continue
        base = sb + '.' + code2word.get(fc, fc); rn = sr + '.<' + code2word.get(fc, fc) + '>'
    elif rn in F12: base = F12[rn]['base_name_elsewhere']          # a declaration that project 12 shares: decided for every project
    else:
        base = resolve3(rn, name)
        if base is None: issues.append(('third', 'release name not mapped', k, rn)); continue
    if base in third_bases:                              # one declaration under two keys (a namespace that had two names): the rows must agree
        if third_bases[base][1:] != (r['decision'], new): issues.append(('third', 'two rows for one declaration, which differ', k, third_bases[base][0]))
        continue
    third_bases[base] = (k, r['decision'], new)
    if base in dec:
        d = dec[base]
        if d['new'] != present: issues.append(('third', 'the present name is not the name the item has', k, d['new'])); continue
        if r['decision'] == 'rename': d.update(third='rename', third_from=present, new=new, why=r['description'], conf=r['confidence'], pid='third review'); stats['third review: renamed, had a decision'] += 1
        else: stats['third review: kept, had a decision'] += 1
    elif base in pre:
        if pre[base][0] != present: issues.append(('third', 'the present name is not the name the item has', k, pre[base][0])); continue
        if r['decision'] == 'rename': third_pre[base] = r; stats['third review: renamed, named in December'] += 1
        else: stats['third review: kept, named in December'] += 1
    else:
        cur = base.rpartition('.')[2]
        if cur not in ev and cur not in SCOPED12:
            if r['decision'] == 'rename': issues.append(('third', 'plain word, renamed', k, new))
            continue                                     # a word the release never coded is the authors' own: it stays
        dec[base] = dict(key=k, kind=kind, cur=cur, new=new, first=new, conf=r['confidence'], why=r['description'], pid='third review', release=rn, final=name,
                         third=r['decision'], third_from=present, check=r['check'])
        stats['third review: ' + ('renamed' if r['decision'] == 'rename' else 'kept') + ', had no decision'] += 1
# ---- the copy of the framework inside the Zilber-Pink namespace follows the original
COPY = 'ArithmeticProofFramework.subgroupInProof.'
for b, d in list(dec.items()):
    if b.startswith(COPY):
        o = b[len(COPY):]
        if o in dec and dec[o]['new'] != d['new']:
            issues.append((d['pid'], 'copy follows the original', d['key'], d['new'] + ' -> ' + dec[o]['new'])); d['new'] = dec[o]['new']; d['why'] = dec[o]['why']; d['conf'] = dec[o]['conf']; stats['copy follows original'] += 1
        elif o in pre and pre[o][0] != d['new']: issues.append((d['pid'], 'copy differs from December name of the original', d['key'], pre[o][0]))
new_pre = dict(pre); kept2 = {}; reason2 = {}
for b, d in dec.items():
    reason2[b] = d['why']
    if d['new'] == d['cur']: kept2[b] = d
    else: new_pre[b] = (d['new'], d['pid'])
for b, r in third_pre.items():                       # names of December that the third review replaced
    new_pre[b] = (r['new_name'], 'third review'); reason2[b] = r['description']
# ---- machine-made words built on a replaced word (data/derived-names.tsv, from derive.py): they follow it
DERIVED_READ = {}
if need(W2 + '/data/derived-overrides.tsv'):
    _ov = table(W2 + '/data/derived-overrides.tsv', ['release_name', 'new_name', 'follows', 'basis', 'confidence', 'description', 'note'])
    DERIVED_READ = {r['release_name']: r for r in _ov if r['basis']}
    # a row with a basis is a name that two readers read: its confidence is that of the reading whose name is published
    # (data/derived-read.tsv, the reader; data/derived-check.tsv, the second check), by the rule used for the decisions
    # below, and its description is the one the check ended with. A row without a basis was set by hand and has neither.
    _dr = {r['new_name']: r for r in table(W2 + '/data/derived-read.tsv', ['key', 'new_name', 'confidence', 'reason'])}
    _dc = {r['name']: r for r in table(W2 + '/data/derived-check.tsv', ['key', 'verdict', 'name', 'description', 'note'])}
    for r in _ov:
        if not r['basis']:
            if r['confidence'] or r['description']: issues.append(('derived', 'malformed answer', r['release_name'], 'a row without a basis has a confidence or a description'))
            continue
        a_, c_ = _dr.get(r['new_name']), _dc.get(r['new_name'])
        if a_ is None or c_ is None or a_['key'] != c_['key'] or c_['verdict'] not in ('ok', 'description') or a_['confidence'] not in ('high', 'medium', 'low'):
            want = 'reviewed' if c_ is not None else None          # the check, or a decision after it, gave the name
        else: want = a_['confidence']
        if want is None or r['confidence'] != want or c_ is None or re.sub(r'\s+', ' ', c_['description']).strip() != r['description']:
            issues.append(('derived', 'confidence or description is not that of the readings', r['release_name'], f"{r['confidence']!r}, expected {want!r}"))
derived = {}
dp = STAGE + '/derived-names.tsv'                       # written by derive.py from the map of the first pass
if '--no-derived' not in sys.argv:
    for r in table(dp, ['release_name', 'base_name', 'current_word', 'new_name', 'stem', 'follows', 'final_name']):
        b = r['base_name']
        if b in new_pre or b in dec: continue
        derived[b] = r
    for b, r in derived.items():
        new_pre[b] = (r['new_name'], 'derived')
        reason2[b] = f"Machine-made name built on the former word `{r['stem']}` of a declaration it refers to; it follows that declaration's new name `{r['follows']}`."
        if r['release_name'] in DERIVED_READ: reason2[b] = DERIVED_READ[r['release_name']]['description']      # read by two readers
    stats['derived names'] = len(derived)
    # ---- the helper lemmas that the edits added beside a theorem (edits/EDITS.md: `<theorem>_gen`, `<theorem>_e1`, ...;
    #      data/edit-helpers.tsv lists the 24 of them with their theorems): a helper is spelled as its theorem with a
    #      suffix, so it follows the theorem's new name; a theorem that keeps its name leaves its helpers as they are
    for r in table(W2 + '/data/edit-helpers.tsv', ['release_name', 'base_name', 'parent_base_name', 'suffix', 'final_name']):
        b, pb = r['base_name'], r['parent_base_name']; cur_ = pb.rpartition('.')[2]
        if b != pb + '_' + r['suffix'] or b in dec or b in derived: issues.append(('edit helper', 'malformed row or a helper that is itself decided', b, '')); continue
        if pb not in new_pre or new_pre[pb][0] == cur_: continue
        newp = new_pre[pb][0]
        derived[b] = dict(release_name=r['release_name'], base_name=b, current_word=cur_ + '_' + r['suffix'], new_name=newp + '_' + r['suffix'], stem=cur_, follows=newp, final_name=r['final_name'])
        new_pre[b] = (newp + '_' + r['suffix'], 'derived'); stats['helpers of edited theorems that follow'] += 1
        reason2[b] = f"A helper lemma that an edit added beside the theorem formerly called `{cur_}` (edits/EDITS.md); it follows that theorem's new name `{newp}`."
    stats['derived names'] = len(derived)
# ---- project-12 words on shared declarations (data/scoped-follow.tsv): in project 12 they take the name the other projects have
follow12 = {}
fp = W2 + '/data/scoped-follow.tsv'
if need(fp):
    for r in table(fp, ['release_name', 'base_name_in_project_12', 'base_name_elsewhere', 'word_in_project_12']):
        b12, bo = r['base_name_in_project_12'], r['base_name_elsewhere']
        tgt = new_pre[bo][0] if bo in new_pre else bo.rpartition('.')[2]
        if tgt == r['word_in_project_12']: continue
        new_pre[b12] = (tgt, 'project 12 follows'); follow12[b12] = dict(release=r['release_name'], word=r['word_in_project_12'], new=tgt, other=bo)
        reason2[b12] = f"In project 12 this declaration carried `{r['word_in_project_12']}`, a word chosen for the four-term-equation development; it now has the name it has in every other project."
    stats['project-12 words on shared declarations'] = len(follow12)
def collisions(pre_):
    ren_ = renamer({}, pre_); img_ = collections.defaultdict(list)
    for n in names_all:
        if not under12(n): img_[ren_(n)].append(n)
    return {k: v for k, v in img_.items() if len(v) > 1 and len({old(x) for x in v}) > 1}
def under12(n):
    # a project-12 copy that takes the name its declaration has elsewhere: meets that name by design (checked within project 12 below)
    return any(n == b or n.startswith(b + '.') for b in follow12) or any(n == b or n.startswith(b + '.') for b in twin12)
old = renamer({}, pre)
names_all = set(M)
for pr in PD:
    names_all |= pickle.load(open(need(f'{WORK}/data/index-{pr}.pkl'), 'rb'))[0]      # the constants of every project
# a derived name that collides is dropped (the declaration keeps its machine word)
for _ in range(5):
    col_ = collisions(new_pre); drop = set()
    for k, v in col_.items():
        for x in v:
            ps = x.split('.')
            for i in range(len(ps), 0, -1):
                q = '.'.join(ps[:i])
                if q in derived and q in new_pre: drop.add(q)
    if not drop: break
    for q in drop: del new_pre[q]; del derived[q]; stats['derived names dropped (collision)'] += 1
stats['derived names'] = len(derived)
# ---- collisions: among declarations, and among all constants of the projects (fields included)
ren = renamer({}, new_pre)
img = collections.defaultdict(list)
for n in names_all:
    if not under12(n): img[ren(n)].append(n)
col = {k: v for k, v in img.items() if len(v) > 1}
newcol = {k: v for k, v in col.items() if len({old(x) for x in v}) > 1}
# one name for two declarations of the release, by decision (data/same-name.tsv: qualified_name, release_names, case, note).
# `different projects`: checked here against the constants of each project; `private copies`: checked on the tree by gen_names2.py.
SAME = {}
if need(W2 + '/data/same-name.tsv'):
    SAME = {r['qualified_name']: r for r in table(W2 + '/data/same-name.tsv', ['qualified_name', 'release_names', 'case', 'note'])}
    lacking = [pr for pr in PD if not os.path.exists(f'{WORK}/data/index-{pr}.pkl')]
    if lacking: sys.exit(f'merge2: no index of constants for {lacking}: the names shared by decision cannot be checked against every project')
    per_project = {pr: pickle.load(open(f'{WORK}/data/index-{pr}.pkl', 'rb'))[0] for pr in PD}
for k, v in sorted(newcol.items()):
    r = SAME.get(k); rel = {dec[x]['release'] for x in v if x in dec}
    if r and len(rel) == len(v) and rel == set(r['release_names'].split(' | ')):
        if r['case'] == 'different projects':
            both = sorted(pr for pr, names in per_project.items() if sum(x in names for x in v) > 1)
            if both: issues.append(('merge', 'same name, but in one project', k, ' '.join(both))); continue
        elif r['case'] != 'private copies': issues.append(('merge', 'same name: unknown case', k, r['case'])); continue
        stats['one name for two declarations, by decision'] += 1; continue
    issues.append(('merge', 'collision', k, ' <= ' + ' | '.join(sorted(v)[:4])))
for k in sorted(set(SAME) - set(newcol)): issues.append(('merge', 'same-name.tsv lists a name that is not shared', k, ''))
if follow12 or twin12:
    img12 = collections.defaultdict(list)
    for n in pickle.load(open(WORK + '/data/index-project-12.pkl', 'rb'))[0]: img12[ren(n)].append(n)
    for k, v in sorted(img12.items()):
        if len(v) > 1 and len({old(x) for x in v}) > 1: issues.append(('merge', 'collision in project 12', k, ' <= ' + ' | '.join(sorted(v)[:4])))
    stats['project-12 names checked for collisions'] = len(img12)
# a new last word equal to a root name of Mathlib, for a namespace or a type
X = pickle.load(open(WORK + '/data/extns.pkl', 'rb'))
extroot = {n.split('.')[0] for n in X['ns']} | {n.split('.')[0] for n in X['names']}
for b, d in dec.items():
    if d['new'] != d['cur'] and d['new'] in extroot and (d['kind'] == 'ns' or (b in M and M[b]['kind'] in ('structure', 'class', 'inductive'))):
        issues.append((d['pid'], 'equals a Mathlib root name', d['key'], d['new']))
# ---- consistency: the same release code and the same resolved statement should get the same decision
from parallel import sigs, text_sigs
bycode = collections.defaultdict(list)
for b, d in dec.items():
    if d['kind'] == 'decl' and b in M: bycode[M[b]['orig'].split('.')[-1]].append(b)
incons = 0
for c, bs in bycode.items():
    groups = collections.defaultdict(list)
    for b in bs:
        for t in text_sigs(M, b): groups[(M[b]['kind'], t)].append(b)
    for (kd, t), g in groups.items():
        g = sorted(set(g))
        if len(g) < 2 or len({dec[b]['new'] for b in g}) == 1: continue
        # same text: do the statements resolve alike?
        by = collections.defaultdict(list)
        for b in g:
            for s in sigs(M, b): by[s].append(b)
        for s, gg in by.items():
            gg = sorted(set(gg))
            if len(gg) > 1 and len({dec[b]['new'] for b in gg}) > 1:
                incons += 1; issues.append(('merge', 'same statement, different names', ' | '.join(f"{dec[b]['final']} -> {dec[b]['new']}" for b in gg[:4]), ''))
stats['same-statement inconsistencies'] = incons
with open(STAGE + '/decisions.tsv', 'w', encoding='utf-8') as f:
    f.write('packet\tkind\tfinal_name\trelease_name\tcurrent_word\tnew_name\tdecision\tconfidence\treason\n')
    for b, d in sorted(dec.items(), key=lambda x: (x[1]['cur'].lower(), x[1]['final'])):
        f.write('\t'.join([d['pid'], d['kind'], d['final'], d['release'], d['cur'], d['new'], 'kept' if d['new'] == d['cur'] else 'renamed', d['conf'], d['why']]) + '\n')
# ---- uses of the words that are not constants: local names (neutral machine-style words) and section labels
LU = pickle.load(open(W2 + '/data/localuses.pkl', 'rb'))
KEEP_LOCAL = {'hNeInProof', 'blockSizeImpl', 'constantSizeCImpl', 'DeductionImpl'}
allwords = set(ev)
used_n = {int(m.group(1)) for w in allwords for m in [re.match(r'argumentInProof_(\d+)$', w)] if m}
nxt = max(used_n) + 1; local = {}
for w in sorted(LU['loc'], key=lambda w: (w.lower(), w)):
    if w in KEEP_LOCAL: continue
    local[w] = f'argumentInProof_{nxt}'; nxt += 1
# words of the pass of 18 Dec that are also local names (data/localuses3.pkl, from a scan like the first): they take the
# next numbers, so that the local words of 17 Dec keep theirs. The scan covers the words of renamed fields too: a
# word that is both a renamed field and a local name must be handled as a local name where a proof binds it.
l3 = W2 + '/data/localuses3.pkl'; local3 = {}
if need(l3):
    fixed = {}                                         # assignments already made (data/local3-assign.tsv) stay
    if need(W2 + '/data/local3-assign.tsv'):
        fixed = {r['word']: r['local_name'] for r in table(W2 + '/data/local3-assign.tsv', ['word', 'local_name'])}
        for w, v in fixed.items(): local[w] = local3[w] = v
        nxt = max([nxt] + [int(v.rsplit('_', 1)[1]) + 1 for v in fixed.values()])
    for w in sorted(pickle.load(open(l3, 'rb'))['loc'], key=lambda w: (w.lower(), w)):
        if w in local or w in KEEP_LOCAL: continue
        local[w] = local3[w] = f'argumentInProof_{nxt}'; nxt += 1
# words that the dictionary wrote for a local name only (a hypothesis or a variable in a proof, never a declaration) and
# that mention a published result or one of the 480 words: neutral words too, by the fixed table data/local4-assign.tsv
# (written by tool/localwords4.py from the dictionary and the finished tree)
l4 = W2 + '/data/local4-assign.tsv'; local4 = {}
if need(l4):
    for r in table(l4, ['word', 'local_name']):
        assert r['word'] not in local and r['word'] in ev, r['word']
        assert r['local_name'] not in set(local.values()) and r['local_name'] not in ev, r['local_name']
        local[r['word']] = local4[r['word']] = r['local_name']
# words that the third review found false of the local names they stand on (the hypothesis says the opposite, or the
# thing is another kind of thing): neutral words too, by the fixed table data/local5-assign.tsv. `local_only`: the
# word names no declaration anywhere, so it is a local name wherever it stands
local5 = {}; local5_only = set()
for r in table(W2 + '/data/local5-assign.tsv', ['word', 'local_name', 'local_only', 'places_listed', 'why']):
    assert r['word'] not in local and r['word'] in ev and r['local_only'] in ('yes', 'no'), r['word']
    assert r['local_name'] not in set(local.values()) and r['local_name'] not in ev, r['local_name']
    local[r['word']] = local5[r['word']] = r['local_name']
    if r['local_only'] == 'yes': local5_only.add(r['word'])
# project-12 words used as local names in project 12: they read as the same local does in the other projects
gp = W2 + '/data/scoped12-general.pkl'; local12 = {}
if need(gp):
    for w, g in pickle.load(open(gp, 'rb')).items():
        if w[0].isupper(): continue                      # the two namespaces
        local12[w] = local.get(g, g)
    local.update(local12)
bw = collections.defaultdict(lambda: [0, 0])
for b_, d in dec.items():
    if d['kind'] != 'field': bw[d['cur']][0 if d['new'] != d['cur'] else 1] += 1
LABELS = ['CMFieldPropertiesImpl', 'PlaceImpl', 'uniformMordellCountSharpEqRoot', 'CurvesImpl', 'cutAndInteriorCoordinates', 'towerImpl', 'sumsImpl',
          'SchemeSettingImpl', 'SiegelImpl', 'ConstantHAbcStatementCondition', 'GenusImpl', 'GenerateImpl']
labels = {}
for w in LABELS:
    r_, k_ = bw.get(w, [0, 0])
    if r_ + k_ and r_ / (r_ + k_) >= 0.8: labels[w] = 'Auxiliary'
# The same for the words that the third reading replaced and that also stand as a section label (data/labels5.tsv: the
# 31 such words with the number of label lines, from a scan of the tree before the final renaming). A section label
# names no declaration, so no reading decided it; left to the rule for bare labels it would take a declaration's new
# name on every section with the same code (`section SampleClassTuple` over lemmas about Frobenius scalings), or fall
# back to a dictionary word that the readings replaced. It becomes `Auxiliary` when at least 80% of the carriers of
# the word that were read were renamed (structure fields counted where no other carrier was read), and stays otherwise.
bwf = collections.defaultdict(lambda: [0, 0])
for b_, d in dec.items(): bwf[d['cur']][0 if d['new'] != d['cur'] else 1] += 1
for b_ in third_pre: bwf[b_.rpartition('.')[2]][0] += 1            # a name of December that the third reading replaced
labels5 = {}
for r in table(W2 + '/data/labels5.tsv', ['word', 'label_lines']):
    w = r['word']; r_, k_ = bw.get(w, [0, 0])
    if r_ + k_ == 0: r_, k_ = bwf.get(w, [0, 0])
    if r_ + k_ == 0: issues.append(('label', 'a word of data/labels5.tsv that no reading decided', w, '')); continue
    if w in labels: continue
    if r_ / (r_ + k_) >= 0.8: labels[w] = 'Auxiliary'; labels5[w] = int(r['label_lines'])
stats['section labels of the third reading made neutral'] = len(labels5); stats['their lines'] = sum(labels5.values())
print('local words:', len(local) - len(local12) - len(local3) - len(local4), '| local words of 18 Dec:', len(local3), '| words of local names only:', len(local4), '| project-12 words as local names:', len(local12), '| labels renamed:', sorted(labels), '| labels kept:', sorted(set(LABELS) - set(labels)))
# local notations whose word is false of them (found by scanning every `notation "word"`, macro and syntax line for the
# words under review): `local notation "artinLSeries_9" => (Polynomial.X : Polynomial ℕ)` in two files of zilber-pink.
# Kept: `AlgebraicNumbersImpl` (notation for AlgebraicClosure ℚ, true) and the tactic macro `proveClosedDistanceConstraints`.
NOTATION = {'artinLSeries_9': 'natPolyX'}
# ---- nothing is written unless every issue is one that was looked at and listed (data/accepted-issues.tsv: packet, kind,
# key, note): a missing packet, missing or unknown keys, a collision or any other issue stops the merge here
ACC = W2 + '/data/accepted-issues.tsv'
accepted = {(r['packet'], r['kind'], r['key']) for r in table(ACC, ['packet', 'kind', 'key', 'note'])}
found_issues = {(str(i[0]), str(i[1]), str(i[2])) for i in issues}
unlisted = sorted(found_issues - accepted)
if unlisted:                                          # in the first pass as in the second
    for i in unlisted[:20]: print('ISSUE not listed as accepted:', ' | '.join(i))
    sys.exit(f'merge2: {len(unlisted)} issues are not in data/accepted-issues.tsv: the map is not written')
for i in sorted(accepted - found_issues): print('note: listed as accepted but not found:', ' | '.join(i))
# the tables that the name tables are written from go into the map, so that gen_names2.py reads them as they were here
put(dict(derived_read=DERIVED_READ, same=SAME, pre=new_pre, word={}, local=local, local_only=sorted(set(local4) | local5_only), third_pre={b: dict(r) for b, r in third_pre.items()}, labels=labels, notation=NOTATION, derived=derived, follow12=follow12, modmap=F.get('modmap', {}), kept=F.get('kept', {}), reason=F.get('reason', {}), kept2=kept2, reason2=reason2, dec=dec),
    STAGE + ('/map-pass1.pkl' if '--no-derived' in sys.argv else '/map-new.pkl'))
print('packets merged:', len(glob.glob(W2 + '/out/h-*.tsv')), '| decisions:', len(dec), dict(stats))
print('confidence of renames:', dict(collections.Counter(d['conf'] for d in dec.values() if d['new'] != d['cur'])))
kinds = collections.Counter(i[1] for i in issues); print('issues:', dict(kinds))
if '--quiet' not in sys.argv:
    seen = collections.Counter()
    for i in issues:
        seen[i[1]] += 1
        if seen[i[1]] <= 12: print('  ', i[0], '|', i[1], '|', ' | '.join(str(x)[:150] for x in i[2:]))
put(issues, STAGE + '/issues.pkl')
