"""Shared by the steps that work on one regeneration, named by its tag: the tag and its directories are checked before
anything of the regeneration is opened, read or replaced."""
import os, re, sys

W2 = '/home/claude/grh/levent/rename2'


_held = []                                           # the locks this program holds, kept open until it ends


def lock_tag(tag, exclusive):
    """Take the lock of a tag (trees/.lock.<tag>) and hold it until this program ends: exclusive for a step that writes
    the tree, its records or its seal (regen.sh, the patch steps, sealing), shared for a step that reads them
    (verifying the seal, copying into the repository, comparing, writing the tables). If it cannot be had at once the
    program stops: no step reads a tree that another is writing, and none writes one that another is reading."""
    import fcntl
    if not isinstance(tag, str) or not re.fullmatch(r'[A-Za-z0-9_][A-Za-z0-9_-]*', tag): sys.exit('refused: the tag must be letters, digits, - or _, and not begin with -')
    top = W2 + '/trees'; p = f'{top}/.lock.{tag}'
    if os.path.islink(top) or not os.path.isdir(top) or os.path.islink(p): sys.exit(f'refused: {p}, or the directory it is in, is a symbolic link or missing')
    fd = os.open(p, os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW, 0o644)
    try: fcntl.flock(fd, (fcntl.LOCK_EX if exclusive else fcntl.LOCK_SH) | fcntl.LOCK_NB)
    except OSError:
        sys.exit(f'refused: trees/{tag} is in use by another step (one that is {"reading or writing" if exclusive else "writing"} it); nothing was done')
    _held.append(fd)


def lock_worktree(wt):
    """Take the lock of a repository work tree, exclusively, and hold it until this program ends: the lock is on its
    directory projects/ itself, so no file is added to the checkout. apply_tree.sh takes the same lock for its copy, so
    that two steps do not write one work tree at the same time and leave it with the files of two regenerations."""
    import fcntl
    d = os.path.join(wt, 'projects')
    if os.path.islink(wt) or os.path.islink(d) or not os.path.isdir(d): sys.exit(f'refused: {d} is missing or is a symbolic link')
    fd = os.open(d, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try: fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError: sys.exit(f'refused: the work tree {wt} is in use by another step that writes it; nothing was done')
    _held.append(fd)


def checked_tag(tag, records=False, complete=True, exclusive=False):
    """Returns the tag if it is a plain name (letters, digits, - or _; no path, no leading -) and trees/<tag> is a real
    directory directly under a real trees/, marked complete by regen.sh (complete=False: a tree of before that mark was
    introduced, which is only read). With records=True the same is required of the
    record directory data/occ/<tag>, marked by regen.sh --record as holding the records of all 15 projects. Otherwise
    the program stops: no step reaches the tree or the records of another tag, or anything behind a symbolic link.
    The lock of the tag is taken first and held until the program ends: shared, or exclusive for a step that writes."""
    if not isinstance(tag, str) or not re.fullmatch(r'[A-Za-z0-9_][A-Za-z0-9_-]*', tag):
        sys.exit('refused: the tag must be letters, digits, - or _, and not begin with -')
    lock_tag(tag, exclusive)
    need = [(W2 + '/trees', True), (f'{W2}/trees/{tag}', True)] + ([(f'{W2}/trees/{tag}/.complete', False)] if complete else [])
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


def tag_map(tag):
    """The path of the map the tag was regenerated with, trees/<tag>/.map.pkl (regen.sh copies it there before the first
    project): a regular file, not a link. Call it with a tag that checked_tag returned. A map is a pickle, and loading
    a pickle runs what is in it: no step loads one from a path that a tag or an argument could lead elsewhere."""
    p = f'{W2}/trees/{tag}/.map.pkl'
    if os.path.islink(p) or not os.path.isfile(p): sys.exit(f'refused: trees/{tag} has no map of its own (.map.pkl, which regen.sh {tag} writes), or it is not a regular file')
    return p


def kept_map(path):
    """A map named on the command line, for a tree of before each tree kept its own: only a regular file directly in
    rename2/data whose name begins with map-new.pkl (the map in use and the copies kept of earlier ones)."""
    d = W2 + '/data'; p = os.path.abspath(path)
    if (os.path.dirname(p) != d or not os.path.basename(p).startswith('map-new.pkl') or os.path.islink(d) or os.path.islink(p)
            or not os.path.isfile(p) or os.path.realpath(p) != p):
        sys.exit(f'refused: {path} is not a map kept in {d} (a regular file map-new.pkl*)')
    return p


class changing:
    """For a step that changes a regenerated tree and its records after regen.sh has marked them whole (the patch
    steps). On entry the mark of completion is taken away (trees/<tag>/.complete becomes .complete.changing) and the
    seal, if there is one, is removed; the mark is put back only when the block ends without an error. A step that
    fails or is interrupted between two of its replacements therefore leaves a tree that no later step accepts
    (seal_tree.py, apply_tree.sh and the others all require the mark): it has to be regenerated."""
    def __init__(self, tag): self.t = f'{W2}/trees/{tag}'
    def __enter__(self):
        a, b, m = self.t + '/.complete', self.t + '/.complete.changing', self.t + '/.manifest'
        for p in (a, b, m):
            if os.path.islink(p): sys.exit(f'refused: {p} is a symbolic link')
        if not os.path.isfile(a): sys.exit(f'refused: {a} is missing: the tree is not whole (regenerate it)')
        os.replace(a, b)
        if os.path.lexists(m): os.unlink(m)
        return self
    def __exit__(self, kind, value, tb):
        if kind is None: os.replace(self.t + '/.complete.changing', self.t + '/.complete')
        return False
