#!/usr/bin/env python3
"""Section 4 figure: how many avoiding words there are at each length.

For each length L, the number of words of length L (up to renaming of
letters) with no k-power and no r-antipower, from the exhaustive search
records: (5,5) and (6,5) over every alphabet, and (6,6) over the largest
alphabet bound whose search has finished, if any.
The counts are exact; the axis is logarithmic because they span eight
orders of magnitude. The last length with a word and the first length
without one are marked, since a zero count has no place on a log axis.

Run: python3 figures/make_profile.py
"""

# Standard Library
import json
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402

# First Party
from k6_records import scope, settled  # noqa: E402

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
NAVY, GOLD, INK, MUTED = '#1B4F72', '#D49B1A', '#1A1A1A', '#4A5568'


def record(name):
    return json.loads((ROOT / 'certs' / 'records' / name).read_text(
        encoding='utf-8'))


def main():
    series = [
        (record('search_k5_r5_any_n55.json'), NAVY,
         '(5,5), no bound on the letters'),
        (record('search_k6_r5_any_n56.json'), '#50687E',
         '(6,5), no bound on the letters'),
    ]
    k6 = settled()
    if k6['search']:
        series.append((k6['search'], GOLD,
                       f'(6,6), {scope(k6["alpha"])}'))
    fig, ax = plt.subplots(figsize=(3.35, 2.70), dpi=300)
    for rec, color, label in series:
        counts = rec['counts']
        xs = [i + 1 for i, c in enumerate(counts) if c]
        ys = [c for c in counts if c]
        ax.plot(xs, ys, color=color, lw=1.2, label=label)
        last = xs[-1]
        ax.plot([last], [ys[-1]], 'o', color=color, ms=3)
        # The last length with a word, next to its dot: to the right of
        # the highest dot (the (6,5) curve drops just past it), below the
        # others.
        right = ys[-1] > 10
        ax.annotate(str(last), (last, ys[-1]), textcoords='offset points',
                    xytext=(4, 0) if right else (0, -5), fontsize=8,
                    color=color, ha='left' if right else 'center',
                    va='center' if right else 'top')
    ax.set_yscale('log')
    ax.set_ylim(bottom=0.06)
    ax.set_xlabel('word length L', fontsize=8, color=INK)
    ax.set_ylabel('avoiding strings of length L', fontsize=8, color=INK)
    ax.tick_params(labelsize=8, colors=INK)
    ax.legend(fontsize=8, frameon=False, loc='lower left',
              bbox_to_anchor=(0.0, 1.0), borderaxespad=0.2)
    for side in ('top', 'right'):
        ax.spines[side].set_visible(False)
    fig.tight_layout(pad=0.3)
    out = HERE / 'profile.png'
    fig.savefig(out, dpi=300)
    (HERE / 'profile.out').write_text(
        'profile.png 3.35in x 2.70in at 300 DPI; series: ' + '; '.join(
            f'{label}: {sum(rec["counts"])} nonempty strings, longest '
            f'{rec["longest_avoiding_length"]}'
            for rec, _, label in series) + '\n', encoding='utf-8')
    print(out)


if __name__ == '__main__':
    main()
