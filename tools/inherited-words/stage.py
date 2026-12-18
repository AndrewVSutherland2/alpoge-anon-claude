"""Shared by the steps that build the name map (merge2.py, derive.py, layout3.py, layout4.py).

These steps run inside remap.sh, which gives them a directory of their own in which the map is built (the environment
variable REMAP_STAGE). Nothing they write is seen by the regeneration: remap.sh moves the finished map into place in
one step, and only after the last of them has succeeded. Their inputs are all required: an input that is missing, is
not a regular file, or is a table without exactly its columns in every row stops the step."""
import os, sys, csv, pickle, tempfile


def stage():
    d = os.environ.get('REMAP_STAGE', '')
    if not d or os.path.islink(d) or not os.path.isdir(d):
        sys.exit('refused: this step is run by remap.sh, which gives it the directory in which the map is built (REMAP_STAGE)')
    return d


def need(path):
    """An input the step cannot do without: a regular file, not a link. Returns the path."""
    if os.path.islink(path) or not os.path.isfile(path): sys.exit(f'refused: the input {path} is missing or is not a regular file')
    return path


def table(path, columns):
    """The rows of a tab-separated table, as dicts: the header is exactly these columns, and every row has exactly as
    many fields. Anything else stops the step."""
    columns = list(columns)
    with open(need(path), encoding='utf-8', newline='') as f: rows = list(csv.reader(f, delimiter='\t', quoting=csv.QUOTE_NONE))
    if not rows or rows[0] != columns: sys.exit(f'refused: {path} does not have the columns {columns}')
    bad = [i + 1 for i, r in enumerate(rows) if len(r) != len(columns)]
    if bad: sys.exit(f'refused: {path}: lines {bad[:5]} do not have {len(columns)} fields')
    return [dict(zip(columns, r)) for r in rows[1:]]


def put(obj, path):
    """Pickle obj into a file of its own beside path, then move it over path."""
    fd, tmp = tempfile.mkstemp(prefix='.' + os.path.basename(path) + '.', dir=os.path.dirname(os.path.abspath(path)))
    try:
        with os.fdopen(fd, 'wb') as f: pickle.dump(obj, f)
        os.chmod(tmp, 0o644); os.replace(tmp, path)
    except BaseException:
        if os.path.exists(tmp): os.unlink(tmp)
        raise
