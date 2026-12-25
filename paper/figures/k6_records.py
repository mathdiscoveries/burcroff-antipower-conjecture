"""What the run records establish at k = r = 6, for the figure scripts.

Theorem 4 is stated for the alphabet bound CLAIMED (two letters in this
draft). The records must settle length 92 at that bound: an exhaustive
search record certs/records/search_k6_r6_a<a>_n92.json with no word of
length 92, or a verified SAT log certs/records/sat_alpha<a>_92_6_6.log
(s UNSATISFIABLE, s VERIFIED, c VERIFIED). The bound is pinned, not taken
as the largest one with a record, so that a later record cannot change
the figures without the text. Everything else is read from the records.
"""

# Standard Library
import json
from pathlib import Path
import re

CLAIMED = 2
RECORDS = Path(__file__).resolve().parent.parent / 'certs' / 'records'


def sat_log(name):
    """(verified, core lemmas, total lemmas) of a SAT log, or None."""
    path = RECORDS / f'sat_{name}.log'
    if not path.is_file():
        return None
    text = path.read_text(encoding='utf-8')
    verified = ('s UNSATISFIABLE' in text and 's VERIFIED' in text
                and 'c VERIFIED' in text)
    core = re.search(r'c (\d+) of (\d+) lemmas in core', text)
    if not verified or core is None:
        return None
    return int(core.group(1)), int(core.group(2))


def search(alpha):
    path = RECORDS / f'search_k6_r6_a{alpha}_n92.json'
    if not path.is_file():
        return None
    rec = json.loads(path.read_text(encoding='utf-8'))
    return rec if rec['counts'][-1] == 0 else None


def scope(alpha):
    """The alphabet bound in words, as the figures print it."""
    return {2: 'two letters', 3: 'at most three letters'}[alpha]


def unique_note(alpha):
    """How the uniqueness of P is qualified at this alphabet bound."""
    return {2: 'up to swapping a and b', 3: 'up to renaming'}[alpha]


def settled(alpha=CLAIMED):
    """The evidence that settles length 92 on at most alpha letters."""
    found = {'alpha': alpha, 'search': search(alpha),
             'sat': sat_log(f'alpha{alpha}_92_6_6'),
             'unique': sat_log(f'alpha{alpha}_91_6_6_xP')}
    if not (found['search'] or found['sat']):
        raise SystemExit(f'no record settles length 92 at k = 6 on '
                         f'{alpha} letters')
    return found
