# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/certs/check_search.py` | Check a search record of apsearch.c and, with -x, rerun the search. | not named in the text | not run for this page |
| `paper/certs/run_sat.sh` | Copyright (c) 2026 Tyler B. | not named in the text | not run for this page |
| `paper/compute.py` | Hermetic exact verification and computation script for Burcroff antipowers (Draft 4). | Sections 1, 3, 4, 6 | 2 s |
| `paper/figures/k6_records.py` | What the run records establish at k = r = 6, for the figure scripts. | not named in the text | 1 s |
| `paper/figures/make_profile.py` | Section 4 figure: how many avoiding words there are at each length. | not named in the text | 18 s |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Theorem (k = 5): for every alpha >= 2, N_alpha(5,5) = 55, and the alphabet-free threshold is 55 (given UNSAT of burcroffCNF(55,5,5)). | in Lean, from a hypothesis that the program checks | `paper/certs/run_sat.sh` |
| Theorem (k = 6 binary threshold): N_2(6,6) = 92, and up to letter swap P is the unique binary word of length 91 avoiding (6,6). | by the program, not in Lean | `paper/certs/check_search.py` |
| Proposition ((6,5) upper bound & uniqueness): N_alpha(6,5) = 56 for alpha >= 2, and those three binary length-55 words are unique up to letter renaming. | by the program, not in Lean | `paper/certs/check_search.py` |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib.
The programs in C need a C compiler.

## Copies with changes

Read by `compute.py`:

- `certs/records/sat_55_5_5_receipt.json`: the original.

## What was run again, and what was not

On 25 December 2026, on a Linux machine:

- `compute.py` ran in full and gave the recorded numbers again.
- One of the unsatisfiable formulas was solved again (87 seconds), with the recorded result.
- All 15 exhaustive searches in `certs/records/` ran again with `certs/run_search.py` and `certs/apsearch.c`, and every result equals its record. The equality N_2(6,6) = 92 and the upper bound for (6,5) rest on them and are not proved in Lean.

These files belong to the edition 2026-12-21-v8 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `ed32e78a733113ef1ec98ed3a28f1a9894cb7c4cfebab5afb495843095ec6c68`; of this copy: `bca9c72572bc8f1de12ef4d6ba775e4aabda5a7287e2dc9da9f312b825b01c3a`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
