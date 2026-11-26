"""Compare two finite closures under transpose, monotonicity and line deletion."""

import csv
from pathlib import Path


# Table 4 of Collins et al. (arXiv:1604.01257), rows m=6,...,18,
# each starting on the diagonal n=m. Entries are used as upper bounds.
TABLE4 = (
    (26, 29, 32, 36, 39, 42, 45, 48, 50, 53, 56, 58, 61),
    (33, 37, 40, 44, 47, 50, 53, 56, 60, 63, 66, 69),
    (42, 45, 50, 53, 57, 60, 64, 67, 70, 74, 78),
    (49, 54, 59, 64, 67, 70, 73, 77, 81, 85),
    (60, 64, 68, 73, 77, 81, 85, 90, 94),
    (69, 74, 80, 84, 88, 92, 96, 101),
    (80, 86, 91, 96, 99, 103, 109),
    (92, 98, 104, 107, 110, 116),
    (105, 112, 115, 118, 124),
    (120, 123, 126, 132),
    (128, 133, 140),
    (141, 148),
    (156,),
)
NEW_BOUNDS = {(16, 17): 132, (16, 18): 137, (16, 19): 143}
LITERATURE = Path(__file__).resolve().parents[1] / "refs" / "amaro_literature.csv"


def deletion_closure(seeds):
    """Take the fixed point on the symmetric square [6,24] x [6,24]."""
    sizes = range(6, 25)
    bounds = {(m, n): m * n for m in sizes for n in sizes}
    for (m, n), cap in seeds.items():
        bounds[m, n] = bounds[n, m] = min(bounds[m, n], cap)

    while True:
        changed = False
        for m in sizes:
            for n in range(m, 25):
                cap = bounds[m, n]
                # Every edge occurs in exactly m-1 of the m row deletions.
                if m > 6:
                    cap = min(cap, m * bounds[m - 1, n] // (m - 1))
                if n > 6:
                    cap = min(cap, n * bounds[m, n - 1] // (n - 1))
                if m < 24:
                    cap = min(cap, bounds[m + 1, n])
                if n < 24:
                    cap = min(cap, bounds[m, n + 1])
                if cap < bounds[m, n]:
                    bounds[m, n] = bounds[n, m] = cap
                    changed = True
        if not changed:
            return bounds


def improved_cells():
    seeds = {(m, n): cap for m, row in enumerate(TABLE4, 6)
             for n, cap in enumerate(row, m)}
    with LITERATURE.open(encoding="utf-8-sig", newline="") as f:
        for row in csv.DictReader(f):
            m, n, cap = int(row["m"]), int(row["n"]), int(row["UB_lit"])
            seeds[m, n] = min(seeds.get((m, n), cap), cap)
    old = deletion_closure(seeds)
    new = deletion_closure(seeds | NEW_BOUNDS)
    return [(m, n, old[m, n], new[m, n])
            for m in range(8, 25) for n in range(m, 25)
            if new[m, n] < old[m, n]]


if __name__ == "__main__":
    cells = improved_cells()
    window = sum(16 <= m <= 20 and n <= 23 for m, n, _, _ in cells)
    print("m,n,baseline,improved")
    for row in cells:
        print(*row, sep=",")
    print(f"Improved cells: {window} in the stated window, {len(cells)} up to transpose in [8,24]^2.")
    if (window, len(cells)) != (28, 42):
        raise SystemExit("Counts disagree with the manuscript.")
