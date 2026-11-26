"""
Standalone, zero-dependency verifier for Zarankiewicz K_{s,t}-free 0/1 matrices.
Uses pure Python standard library only so it can be audited line-by-line by any human or AI.
"""
import argparse
import csv
import itertools
import json
import sys
from pathlib import Path


def load_matrix(path: Path) -> list[list[int]]:
    text = path.read_text(encoding="utf-8").strip()
    if path.suffix.lower() == ".json":
        obj = json.loads(text)
        if isinstance(obj, dict):
            for key in ("matrix", "A", "witness", "grid", "rows"):
                if key in obj:
                    obj = obj[key]
                    break
        mat = [[int(x) for x in row] for row in obj]
    else:
        rows = []
        for line in text.splitlines():
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            if "," in line:
                parts = [p.strip() for p in line.split(",") if p.strip() != ""]
            elif " " in line or "\t" in line:
                parts = line.split()
            else:
                parts = list(line)
            rows.append([int(x) for x in parts])
        mat = rows

    if not mat:
        raise ValueError("Empty matrix")
    n_cols = len(mat[0])
    for r_idx, row in enumerate(mat):
        if len(row) != n_cols:
            raise ValueError(f"Row {r_idx} length {len(row)} != {n_cols}")
        for c_idx, val in enumerate(row):
            if val not in (0, 1):
                raise ValueError(f"Invalid entry ({r_idx},{c_idx})={val}; expected 0 or 1")
    return mat


def verify_k_st_free(mat: list[list[int]], s: int = 3, t: int = 3) -> dict:
    """
    Independent exact check:
    For every s-tuple of rows, count how many columns have 1 in all s rows.
    If that count >= t, return the exact witness (s rows, t columns) of K_{s,t}.
    """
    m = len(mat)
    n = len(mat[0])
    ones = sum(sum(row) for row in mat)
    row_masks = []
    for row in mat:
        mask = 0
        for c, val in enumerate(row):
            if val == 1:
                mask |= (1 << c)
        row_masks.append(mask)

    row_degrees = [mask.bit_count() for mask in row_masks]
    col_degrees = [sum(mat[r][c] for r in range(m)) for c in range(n)]

    k_st_count = 0
    first_violation = None

    for row_comb in itertools.combinations(range(m), s):
        common = row_masks[row_comb[0]]
        for r in row_comb[1:]:
            common &= row_masks[r]
            if common.bit_count() < t:
                break
        cnt = common.bit_count()
        if cnt >= t:
            # Number of K_{s,t} in this row tuple is C(cnt, t)
            comb_cnt = 1
            for i in range(t):
                comb_cnt = comb_cnt * (cnt - i) // (i + 1)
            k_st_count += comb_cnt
            if first_violation is None:
                cols = [c for c in range(n) if (common >> c) & 1][:t]
                first_violation = {"rows": list(row_comb), "cols": cols}

    return {
        "valid": k_st_count == 0,
        "m": m,
        "n": n,
        "s": s,
        "t": t,
        "ones": ones,
        "k_st_count": k_st_count,
        "first_violation": first_violation,
        "row_degrees_sorted": sorted(row_degrees),
        "col_degrees_sorted": sorted(col_degrees),
    }


def self_test(witness_path: Path) -> None:
    mat = load_matrix(witness_path)
    res_pos = verify_k_st_free(mat, 3, 3)
    assert res_pos["valid"], f"Positive control failed on {witness_path}: {res_pos}"

    # Construct a guaranteed negative control by forcing a 3x3 all-ones block at rows 0,1,2 cols 0,1,2
    bad = [row[:] for row in mat]
    for r in range(3):
        for c in range(3):
            bad[r][c] = 1
    res_neg = verify_k_st_free(bad, 3, 3)
    assert not res_neg["valid"] and res_neg["k_st_count"] >= 1, "Negative control failed!"
    print(f"[SELF-TEST PASS] Positive: {res_pos['m']}x{res_pos['n']} ones={res_pos['ones']} valid=True | "
          f"Negative: valid=False k33_count={res_neg['k_st_count']} first={res_neg['first_violation']}")


def main() -> None:
    parser = argparse.ArgumentParser(description="Standalone Zarankiewicz K_{s,t}-free matrix verifier")
    parser.add_argument("file", type=Path, help="Path to CSV/JSON/text 0-1 matrix")
    parser.add_argument("-s", type=int, default=3)
    parser.add_argument("-t", type=int, default=3)
    parser.add_argument("--self-test", action="store_true", help="Run positive & negative control checks")
    args = parser.parse_args()

    if args.self_test:
        self_test(args.file)
        return

    mat = load_matrix(args.file)
    res = verify_k_st_free(mat, args.s, args.t)
    print(json.dumps(res, indent=2))
    sys.exit(0 if res["valid"] else 1)


if __name__ == "__main__":
    main()
