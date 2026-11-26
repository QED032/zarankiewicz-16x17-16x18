"""
Resumable multi-core chunk runner for orderly_14x19.exe.
Partitions the canonical augmentation tree at level `split_level` into `W` chunks (mod W),
runs up to `workers` processes in parallel, saves per-chunk logs, and supports instant resume.
"""
import argparse
import re
import subprocess
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path


def run_chunk(args):
    exe, N, F, T, Z_str, extra_flags, split_level, W, idx, log_dir = args
    log_path = Path(log_dir) / f"c{idx:04d}.log"
    done_marker = Path(log_dir) / f"c{idx:04d}.done"
    if done_marker.exists():
        return idx, "SKIPPED", 0, 0.0

    cmd = [
        str(exe), str(N), str(F), str(T), Z_str,
        *extra_flags,
        "-s", str(split_level), str(W), str(idx),
        "-o", str(Path(log_dir) / f"found_c{idx:04d}.txt"),
    ]
    t0 = time.perf_counter()
    res = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.perf_counter() - t0
    log_path.write_text(res.stdout + ("\nSTDERR:\n" + res.stderr if res.stderr else ""), encoding="utf-8")

    if res.returncode != 0:
        return idx, f"ERR({res.returncode})", -1, dt

    m = re.search(r"final \(>= T=\d+\): (\d+)", res.stdout)
    nfinal = int(m.group(1)) if m else -1
    if nfinal >= 0:
        done_marker.write_text(f"final={nfinal} time={dt:.2f}s\n", encoding="utf-8")
    return idx, "OK", nfinal, dt


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--exe", type=Path, required=True)
    parser.add_argument("-N", type=int, required=True)
    parser.add_argument("-F", type=int, required=True)
    parser.add_argument("-T", type=int, required=True)
    parser.add_argument("-Z", type=str, required=True)
    parser.add_argument("--min-r", type=int, default=0)
    parser.add_argument("--min-c", type=int, default=0)
    parser.add_argument("--min-2c", type=int, default=0)
    parser.add_argument("--split-level", type=int, default=4)
    parser.add_argument("--chunks", type=int, default=120)
    parser.add_argument("--workers", type=int, default=16)
    parser.add_argument("--out-dir", type=Path, required=True)
    args = parser.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    extra = []
    if args.min_r > 0:
        extra += ["-R", str(args.min_r)]
    if args.min_c > 0:
        extra += ["-C", str(args.min_c)]
    if args.min_2c > 0:
        extra += ["-P", str(args.min_2c)]

    tasks = [
        (args.exe, args.N, args.F, args.T, args.Z, extra, args.split_level, args.chunks, i, args.out_dir)
        for i in range(args.chunks)
    ]

    t0 = time.perf_counter()
    done_cnt = 0
    total_found = 0
    cpu_secs = 0.0
    print(f"Launching {args.chunks} chunks on {args.workers} workers -> {args.out_dir}", flush=True)
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(run_chunk, t) for t in tasks]
        for fut in as_completed(futs):
            idx, status, nfinal, dt = fut.result()
            done_cnt += 1
            cpu_secs += dt
            if nfinal > 0:
                total_found += nfinal
                print(f"  [!!! FOUND !!!] chunk {idx}: nfinal={nfinal} ({dt:.1f}s)", flush=True)
            if done_cnt % 10 == 0 or done_cnt == args.chunks or status.startswith("ERR"):
                wall = time.perf_counter() - t0
                print(
                    f"  Progress: {done_cnt}/{args.chunks} | wall={wall:.1f}s | cpu={cpu_secs:.1f}s "
                    f"| total_found={total_found} | last=c{idx:04d}({status},{dt:.1f}s)",
                    flush=True,
                )

    print(f"ALL DONE: chunks={done_cnt}/{args.chunks}, total_found={total_found}, wall={time.perf_counter()-t0:.1f}s, cpu={cpu_secs/3600:.3f}h")


if __name__ == "__main__":
    main()
