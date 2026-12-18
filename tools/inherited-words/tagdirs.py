"""Shared by the steps that work on one regeneration, named by its tag: the tag and its directories are checked before
anything of the regeneration is opened, read or replaced."""
import os, re, sys

W2 = '/home/claude/grh/levent/rename2'


def checked_tag(tag, records=False):
    """Returns the tag if it is a plain name (letters, digits, - or _; no path, no leading -) and trees/<tag> is a real
    directory directly under a real trees/, marked complete by regen.sh. With records=True the same is required of the
    record directory data/occ/<tag>, marked by regen.sh --record as holding the records of all 15 projects. Otherwise
    the program stops: no step reaches the tree or the records of another tag, or anything behind a symbolic link."""
    if not isinstance(tag, str) or not re.fullmatch(r'[A-Za-z0-9_][A-Za-z0-9_-]*', tag):
        sys.exit('refused: the tag must be letters, digits, - or _, and not begin with -')
    need = [(W2 + '/trees', True), (f'{W2}/trees/{tag}', True), (f'{W2}/trees/{tag}/.complete', False)]
    if records: need += [(W2 + '/data', True), (W2 + '/data/occ', True), (f'{W2}/data/occ/{tag}', True), (f'{W2}/data/occ/{tag}/.recorded', False)]
    for p, is_dir in need:
        if os.path.islink(p) or not (os.path.isdir(p) if is_dir else os.path.isfile(p)):
            sys.exit(f'refused: {p} is missing, is a symbolic link or is not a {"directory" if is_dir else "regular file"}'
                     + ('' if is_dir else f' (regen.sh {tag}' + (' --record' if p.endswith('.recorded') else '') + ' writes it)'))
    for a, b in ((f'{W2}/trees/{tag}', f'{W2}/trees'), (f'{W2}/data/occ/{tag}', f'{W2}/data/occ')):
        if os.path.isdir(a) and os.path.realpath(a) != os.path.join(os.path.realpath(b), tag): sys.exit(f'refused: {a} does not resolve to a directory directly under {b}')
    return tag


def record_archive(tag, project):
    """The path of one project's record archive of the tag: a regular file, not a link."""
    p = f'{W2}/data/occ/{tag}/{project}.jsonl.gz'
    if os.path.islink(p) or not os.path.isfile(p): sys.exit(f'refused: {p} is missing or is not a regular file')
    return p
