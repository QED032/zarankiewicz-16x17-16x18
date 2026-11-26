#!/usr/bin/env python3
"""
Fetch J. Amaro's unmodified orderly.c at the exact upstream commit and apply
our unified diff (src/DIFF_FROM_AMARO.patch) to reconstruct src/orderly_z1618.c.
Standard library only.
"""
import hashlib
import re
import urllib.request
from pathlib import Path

UPSTREAM_URL = (
    "https://raw.githubusercontent.com/joaoamaro70/zarankiewicz/"
    "d9ce644d9e6f25d242493fc4f97cb71fc4ad844d/approaches/orderly/orderly.c"
)
EXPECTED_ORIG_SHA256 = "9d6a6614a2333bcaa4893a37413f1f8b47b8ec46f9d172a773c9ff9967fe7c06"
EXPECTED_PATCHED_SHA256 = "db8ccc18d70187cc9e438f026a86b7232e70e8bd139e4b920ceffd5795d73ce4"

def apply_unified_diff(orig_lines, patch_text):
    out = []
    idx = 0
    lines = patch_text.splitlines(keepends=True)
    i = 0
    while i < len(lines):
        m = re.match(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", lines[i])
        if not m:
            i += 1
            continue
        old_start = int(m.group(1)) - 1
        while idx < old_start:
            out.append(orig_lines[idx])
            idx += 1
        i += 1
        while i < len(lines) and not lines[i].startswith("@@"):
            ln = lines[i]
            if ln.startswith(" "):
                assert orig_lines[idx] == ln[1:], f"Context mismatch at line {idx+1}"
                out.append(orig_lines[idx])
                idx += 1
            elif ln.startswith("-"):
                assert orig_lines[idx] == ln[1:], f"Delete mismatch at line {idx+1}"
                idx += 1
            elif ln.startswith("+"):
                out.append(ln[1:])
            i += 1
    while idx < len(orig_lines):
        out.append(orig_lines[idx])
        idx += 1
    return "".join(out)

def main():
    root = Path(__file__).resolve().parent
    orig_path = root / "orderly_amaro_orig.c"
    out_path = root / "orderly_z1618.c"
    patch_path = root / "DIFF_FROM_AMARO.patch"

    if not orig_path.exists():
        print(f"Downloading upstream orderly.c from {UPSTREAM_URL} ...")
        raw = urllib.request.urlopen(UPSTREAM_URL, timeout=30).read()
    else:
        raw = orig_path.read_bytes()

    norm = raw.replace(b"\r\n", b"\n")
    got_orig = hashlib.sha256(norm).hexdigest()
    if got_orig != EXPECTED_ORIG_SHA256:
        raise SystemExit(f"Upstream SHA-256 mismatch: {got_orig} != {EXPECTED_ORIG_SHA256}")
    orig_path.write_bytes(norm)

    patch_txt = patch_path.read_text(encoding="utf-8").replace("\r\n", "\n")
    patched = apply_unified_diff(norm.decode("utf-8").splitlines(keepends=True), patch_txt)
    patched_bytes = patched.encode("utf-8")
    got_patched = hashlib.sha256(patched_bytes).hexdigest()
    if got_patched != EXPECTED_PATCHED_SHA256:
        raise SystemExit(f"Patched SHA-256 mismatch: {got_patched} != {EXPECTED_PATCHED_SHA256}")
    out_path.write_bytes(patched_bytes)
    print(f"OK: reconstructed {out_path.name} (SHA-256: {got_patched})")

if __name__ == "__main__":
    main()
