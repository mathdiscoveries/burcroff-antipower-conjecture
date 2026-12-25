#!/usr/bin/env python3
# Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
# Written by AI systems built and directed by Tyler B. Hughes for
# Draft 1 of the Burcroff antipower paper.
"""Check a search record of apsearch.c and, with -x, rerun the search.

The input is an archived record written by certs/run_search.py. The checks
read only deterministic fields (no wall time), so the printed text is the
same on every run with the same record:

* the record is bound to its input by its SHA-256 and its parameters;
* every field it reads has its JSON type: the counts, the letter tally, the
  node count, the lengths and the parameters are JSON integers (never true,
  false or a float such as 56.0, which Python's == takes for 1, 0 or 56),
  the words and digests are strings;
* no restricted growth string of length n avoids (k, r): count[n] == 0;
* count[n - 1] equals the number of listed words of length n - 1, which
  equals the expected count given with -c;
* every listed word is a restricted growth string, the words are pairwise
  distinct, their letter tally equals the record's, and the number of
  letters of each word is at most the one given with -l;
* every listed word avoids (k, r) by a direct test of every factor, written
  from the definitions and independent of apsearch.c;
* each word given with -W is listed (with -W, the listed words are exactly
  the given ones).

With -x, the same enumerator (the binary and source pinned in the record)
runs again through certs/run_search.py into a fresh folder under
replay_work/replay/, never over the archived record, and its node count, counts,
letter tally and words must equal the record's, each with its JSON type.
The timing of the rerun
stays in that folder. The last line, printed only when every check passes,
is

    ACCEPT <record stem>: count[<n>]=0 count[<n-1>]=<c> letters<=<l> ...

and the exit status is 0; otherwise the reason is printed and the exit
status is 1.

Run: python3 certs/check_search.py -i certs/records/search_k6_r5_any_n56.json
         -c 3 -l 2 -x
"""

# Standard Library
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
DRAFT = HERE.parent
SOURCE = HERE / 'apsearch.c'
BINARY = DRAFT / 'replay_work' / 'tools' / 'bin' / 'apsearch'
DETERMINISTIC = ('nodes', 'counts', 'letters', 'words', 'length', 'power',
                 'antipower', 'alphabet', 'report_length',
                 'apsearch_c_sha256', 'binary_sha256')


class Reject(Exception):
    """A check failed; the message says which."""


INTS = ('nodes', 'length', 'power', 'antipower', 'alphabet', 'report_length',
        'longest_avoiding_length', 'parts', 'depth')
INT_LISTS = ('counts', 'letters')
STRS = ('apsearch_c_sha256', 'binary_sha256')


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def exact(a, b):
    """Equal values of equal JSON types (false is not 0, 56.0 is not 56)."""
    if type(a) is not type(b):
        return False
    if isinstance(a, list):
        return len(a) == len(b) and all(map(exact, a, b))
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(exact(a[k], b[k]) for k in a)
    return a == b


def check_types(rec):
    """Reject a record whose fields lack their JSON types."""
    if type(rec) is not dict:
        raise Reject('the record is not a JSON object')
    missing = [key for key in INTS + INT_LISTS + STRS + ('words',)
               if key not in rec]
    if missing:
        raise Reject('missing fields: ' + ', '.join(missing))
    for key in INTS:
        if type(rec[key]) is not int:
            raise Reject(f'{key} is not a JSON integer: {rec[key]!r}')
    for key in INT_LISTS:
        value = rec[key]
        if type(value) is not list or any(type(x) is not int for x in value):
            raise Reject(f'{key} is not a list of JSON integers')
    for key in STRS:
        if type(rec[key]) is not str:
            raise Reject(f'{key} is not a string')
    words = rec['words']
    if type(words) is not list or any(type(w) is not str for w in words):
        raise Reject('words is not a list of strings')


def has_power(word, k):
    """True when some factor of word is a k-power of a nonempty block."""
    assert k >= 1
    n = len(word)
    for m in range(1, n // k + 1):
        for i in range(n - k * m + 1):
            block = word[i:i + m]
            if all(word[i + j * m:i + j * m + m] == block for j in range(k)):
                return True
    return False


def has_antipower(word, r):
    """True when some factor of word is r pairwise distinct blocks."""
    assert r >= 1
    n = len(word)
    for m in range(1, n // r + 1):
        for i in range(n - r * m + 1):
            blocks = {word[i + j * m:i + j * m + m] for j in range(r)}
            if len(blocks) == r:
                return True
    return False


def is_rgf(word):
    """True when each letter is at most one more than every earlier one."""
    seen = []
    for c in word:
        if c not in seen:
            if c != chr(ord('a') + len(seen)):
                return False
            seen.append(c)
    return True


def check_record(rec, args, out):
    check_types(rec)
    n, k, r = rec['length'], rec['power'], rec['antipower']
    alpha, report = rec['alphabet'], rec['report_length']
    counts, words = rec['counts'], rec['words']
    out.append(f'parameters n={n} k={k} r={r} '
               f'alphabet={"any" if alpha >= n else alpha} report={report}')
    out.append(f'apsearch.c sha256 {rec["apsearch_c_sha256"]}')
    out.append(f'apsearch binary sha256 {rec["binary_sha256"]}')
    if report != n - 1:
        raise Reject(f'report length {report} is not n - 1 = {n - 1}')
    if len(counts) != n:
        raise Reject(f'{len(counts)} counts for lengths 1..{n}')
    if sum(counts) != rec['nodes']:
        raise Reject('the node count is not the sum of the counts')
    out.append('nodes (nonempty restricted growth strings, the empty root '
               f'not counted) {rec["nodes"]}')
    out.append(f'count[{n}] = {counts[n - 1]}')
    out.append(f'count[{n - 1}] = {counts[n - 2]}')
    if counts[n - 1] != 0:
        raise Reject(f'{counts[n - 1]} avoiding strings of length {n}')
    if counts[n - 2] != args.count:
        raise Reject(f'count[{n - 1}] = {counts[n - 2]}, expected '
                     f'{args.count}')
    if len(words) != counts[n - 2] or len(set(words)) != len(words):
        raise Reject('the listed words are not the counted ones')
    if any(len(w) != n - 1 or not is_rgf(w) for w in words):
        raise Reject('a listed word is not a restricted growth string of '
                     f'length {n - 1}')
    used = [len(set(w)) for w in words]
    tally = [used.count(u) for u in range(1, len(rec['letters']) + 1)]
    if tally != rec['letters']:
        raise Reject('the letter tally does not match the words')
    if max(used) > args.letters:
        raise Reject(f'a listed word uses {max(used)} letters, more than '
                     f'{args.letters}')
    spread = ', '.join(f'{u} letters: {used.count(u)}'
                       for u in sorted(set(used)))
    out.append(f'words[{n - 1}]: {len(words)} listed, pairwise distinct, '
               f'restricted growth strings; {spread}')
    good = sum(not has_power(w, k) and not has_antipower(w, r)
               for w in words)
    out.append(f'words[{n - 1}] with no {k}-power and no {r}-antipower '
               f'(direct test of every factor): {good}/{len(words)}')
    if good != len(words):
        raise Reject('a listed word contains a forbidden pattern')
    for w in args.word or []:
        out.append(f'expected word listed: {w}')
        if w not in words:
            raise Reject(f'the word {w} is not listed')
    if args.word and sorted(args.word) != sorted(words):
        raise Reject('the listed words are not exactly the given ones')


def replay(rec, record_path, out):
    stamp = datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%SZ')
    # mkdtemp creates a folder of its own atomically, so two replays started
    # in the same second never share one.
    (DRAFT / 'replay_work' / 'replay').mkdir(parents=True, exist_ok=True)
    outdir = Path(tempfile.mkdtemp(prefix=f'{record_path.stem}-{stamp}-',
                                   dir=DRAFT / 'replay_work' / 'replay'))
    fresh = outdir / record_path.name
    if sha256(SOURCE) != rec['apsearch_c_sha256']:
        raise Reject('certs/apsearch.c differs from the recorded source')
    if sha256(BINARY) != rec['binary_sha256']:
        raise Reject('the apsearch binary differs from the recorded one')
    cmd = [sys.executable, str(HERE / 'run_search.py'),
           '-n', str(rec['length']), '-k', str(rec['power']),
           '-r', str(rec['antipower']), '-a', str(rec['alphabet']),
           '-L', str(rec['report_length']), '-w',
           '-P', str(rec['parts']), '-d', str(rec['depth']),
           '-b', str(BINARY), '-o', str(fresh)]
    with open(outdir / 'run_search.stdout', 'w', encoding='utf-8') as log:
        status = subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT)
    if status.returncode != 0:
        raise Reject(f'the rerun exited {status.returncode}')
    new = json.loads(fresh.read_text(encoding='utf-8'))
    diff = [key for key in DETERMINISTIC
            if key not in new or not exact(new[key], rec[key])]
    if diff:
        raise Reject('the rerun differs from the record in ' + ', '.join(diff))
    out.append('replay: a fresh run of the same enumerator equals the record '
               'in nodes, counts, letters and words')


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('-i', '--record', required=True,
                    help='archived record (certs/records/search_*.json)')
    ap.add_argument('-c', '--count', type=int, required=True,
                    help='expected number of strings of length n - 1')
    ap.add_argument('-l', '--letters', type=int, required=True,
                    help='largest number of letters a listed word may use')
    ap.add_argument('-W', '--word', action='append',
                    help='a word that must be listed (repeatable)')
    ap.add_argument('-x', '--replay', action='store_true',
                    help='rerun the enumerator into replay_work/replay/')
    args = ap.parse_args()
    path = Path(args.record)
    if not path.is_absolute():
        path = (DRAFT / path) if (DRAFT / path).exists() else path.resolve()
    out = [f'record {path.name} sha256 {sha256(path)}']
    try:
        rec = json.loads(path.read_text(encoding='utf-8'))
        check_record(rec, args, out)
        if args.replay:
            replay(rec, path, out)
    except Reject as exc:
        out.append(f'REJECT {path.stem}: {exc}')
        print('\n'.join(out))
        return 1
    n = rec['length']
    tail = f' words={"+".join(args.word)}' if args.word else ''
    out.append(f'ACCEPT {path.stem}: count[{n}]=0 count[{n - 1}]={args.count}'
               f' letters<={args.letters}{tail}')
    print('\n'.join(out))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
