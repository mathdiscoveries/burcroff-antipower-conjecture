# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/certs/apsearch.c` | apsearch.c: exhaustive search for words with no k-power and no r-antipower. | not named in the text | not run for this page; used by `certs/check_search.py`, `certs/run_search.py` |
| `paper/certs/check_search.py` | Check a search record of apsearch.c and, with -x, rerun the search. | Section 4 | not run for this page |
| `paper/certs/run_sat.sh` | Copyright (c) 2026 Tyler B. | Section 4 | not run for this page |
| `paper/certs/run_search.py` | Run apsearch.c in parallel parts and merge the parts into one record. | not named in the text | not run for this page; used by `certs/check_search.py` |
| `paper/compute.py` | Hermetic exact verification and computation script for Burcroff antipowers. | Sections 1, 3, 4, 6 | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Theorem (k = 5): for every alpha >= 2, N_alpha(5,5) = 55, and the alphabet-free threshold is 55 (given UNSAT of burcroffCNF(55,5,5)). | in Lean, from a hypothesis that the program checks | `paper/certs/run_sat.sh`, not run for this page; no record of its output lies beside it |
| Theorem (k = 6 binary threshold): N_2(6,6) = 92, and up to letter swap P is the unique binary word of length 91 avoiding (6,6). | by the program, not in Lean | `paper/certs/check_search.py`, not run for this page; no record of its output lies beside it |
| Proposition ((6,5) upper bound & uniqueness): N_alpha(6,5) = 56 for alpha >= 2, and those three binary length-55 words are unique up to letter renaming. | by the program, not in Lean | `paper/certs/check_search.py`, not run for this page; no record of its output lies beside it |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
They need Python 3 and no other package.
The programs in C need a C compiler.

## Copies with changes

Read by `compute.py`:

- `certs/records/sat_55_5_5_receipt.json`: the original.

These files belong to the edition 2026-12-27-v9 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `3b838d8551ff905e8004c22cd7e0f6d184d2fbca5457dec0f146bd0eb1da7ebd`; of this copy: `f714ca6a0a30a46dcff99c30d52b327c25addec0e486695403d2db7e393a09ef`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
