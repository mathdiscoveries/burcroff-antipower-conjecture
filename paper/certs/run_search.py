#!/usr/bin/env python3
# Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
# Written by AI systems built and directed by Tyler B. Hughes for
# Draft 1 of the Burcroff antipower paper.
"""Run apsearch.c in parallel parts and merge the parts into one record.

The record (JSON) holds the merged count of avoiding words for every length
1..N (up to renaming of letters; the empty word, the root of the search, is
not counted), the total node count, the words of the reported length with
their letter counts, the parameters, the SHA-256 of the source and binary,
and the wall time. The output must not exist yet: an archived record is
never overwritten (a rerun goes to a fresh path; certs/check_search.py -x
does this and compares the two). The check at the start only saves a
useless enumeration; the guarantee is the publication at the end. The
complete record is written to a temporary file beside the output and then
hard-linked to the output path, an atomic step that fails when the path
exists, so of two runs given the same output the first to finish publishes
its record and the other exits 1, leaving the existing record untouched and
its own record at the temporary path it names.

Run: python3 certs/run_search.py -n 55 -k 5 -r 5 -a 55 -o replay_work/replay/x.json
"""

# Standard Library
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'apsearch.c'


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def run_part(binary, args, part, parts, depth):
    cmd = [str(binary), '-n', str(args.length), '-k', str(args.power),
           '-r', str(args.antipower), '-a', str(args.alphabet),
           '-d', str(depth), '-i', str(part), '-P', str(parts),
           '-L', str(args.report or args.length)]
    if args.words:
        cmd.append('-w')
    out = subprocess.run(cmd, check=True, capture_output=True, text=True)
    return out.stdout


def parse(stdout):
    rec = {'words': []}
    for line in stdout.splitlines():
        head, _, rest = line.partition(' ')
        if head == 'nodes':
            rec['nodes'] = int(rest)
        elif head == 'counts':
            rec['counts'] = [int(x) for x in rest.split()]
        elif head == 'letters':
            rec['letters'] = [int(x) for x in rest.split()]
        elif head == 'word':
            rec['words'].append(rest)
    return rec


def merge(parts):
    out = {'nodes': sum(p['nodes'] for p in parts)}
    out['counts'] = [sum(col) for col in zip(*(p['counts'] for p in parts))]
    out['letters'] = [sum(col) for col in zip(*(p['letters'] for p in parts))]
    out['words'] = sorted(w for p in parts for w in p['words'])
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('-n', '--length', type=int, required=True)
    ap.add_argument('-k', '--power', type=int, required=True)
    ap.add_argument('-r', '--antipower', type=int, required=True)
    ap.add_argument('-a', '--alphabet', type=int, required=True)
    ap.add_argument('-L', '--report', type=int, default=0,
                    help='length whose words are tallied (default: -n)')
    ap.add_argument('-w', '--words', action='store_true',
                    help='record the tallied words')
    ap.add_argument('-P', '--parts', type=int, default=8,
                    help='number of parallel parts')
    ap.add_argument('-d', '--depth', type=int, default=0,
                    help='split depth (default: none for one part)')
    ap.add_argument('-b', '--binary', default=str(
        HERE.parent / 'replay_work' / 'tools' / 'bin' / 'apsearch'),
                    help='the compiled apsearch.c')
    ap.add_argument('-o', '--out', required=True,
                    help='record to write (must not exist)')
    args = ap.parse_args()
    if Path(args.out).exists():
        ap.error(f'{args.out} exists; archived records are never overwritten')
    depth = args.depth if args.parts > 1 else 0
    start = time.time()
    with ThreadPoolExecutor(max_workers=args.parts) as pool:
        outs = list(pool.map(
            lambda i: run_part(args.binary, args, i, args.parts, depth),
            range(args.parts)))
    rec = merge([parse(o) for o in outs])
    counts = rec['counts']
    longest = max((i + 1 for i, c in enumerate(counts) if c), default=0)
    rec.update({
        'length': args.length, 'power': args.power,
        'antipower': args.antipower, 'alphabet': args.alphabet,
        'report_length': args.report or args.length,
        'longest_avoiding_length': longest,
        'parts': args.parts, 'depth': depth,
        'apsearch_c_sha256': sha256(SOURCE),
        'binary_sha256': sha256(args.binary),
        'wall_seconds': round(time.time() - start, 1),
    })
    publish(rec, Path(args.out))
    print(json.dumps({k: v for k, v in rec.items()
                      if k not in ('counts', 'words')}))
    return 0


def publish(rec, out):
    """Write the complete record to `out` atomically; never replace it."""
    out.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=f'.{out.name}.', suffix='.part',
                               dir=out.parent)
    with os.fdopen(fd, 'w', encoding='utf-8') as fh:
        fh.write(json.dumps(rec, indent=1) + '\n')
        fh.flush()
        os.fsync(fh.fileno())
    try:
        os.link(tmp, out)
    except FileExistsError:
        raise SystemExit(f'run_search: {out} appeared while this run was '
                         f'searching and is kept unchanged; this run\'s '
                         f'record is at {tmp}') from None
    os.unlink(tmp)


if __name__ == '__main__':
    raise SystemExit(main())
