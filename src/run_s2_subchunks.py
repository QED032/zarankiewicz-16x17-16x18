import argparse, re, subprocess, time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

def run_sub(args):
    exe, N, F, T, Z, r, c, S, W, I, S2, W2, idx, out_dir = args
    log_p = Path(out_dir) / f"s{idx:03d}.log"
    done_p = Path(out_dir) / f"s{idx:03d}.done"
    if done_p.exists():
        return idx, "SKIP", 0, 0.0
    cmd = [
        str(exe), str(N), str(F), str(T), Z,
        "-R", str(r), "-C", str(c),
        "-s", str(S), str(W), str(I),
        "-s2", str(S2), str(W2), str(idx),
        "-o", str(Path(out_dir) / f"found_s{idx:03d}.txt"),
    ]
    t0 = time.perf_counter()
    res = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.perf_counter() - t0
    log_p.write_text(res.stdout + ("\nSTDERR:\n" + res.stderr if res.stderr else ""), encoding="utf-8")
    if res.returncode != 0:
        return idx, f"ERR({res.returncode})", -1, dt
    m = re.search(r"final \(>= T=\d+\): (\d+)", res.stdout)
    nfin = int(m.group(1)) if m else -1
    if nfin >= 0:
        done_p.write_text(f"final={nfin} time={dt:.2f}s\n", encoding="utf-8")
    return idx, "OK", nfin, dt

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--exe", required=True)
    ap.add_argument("-N", type=int, required=True)
    ap.add_argument("-F", type=int, required=True)
    ap.add_argument("-T", type=int, required=True)
    ap.add_argument("-Z", required=True)
    ap.add_argument("--min-r", type=int, required=True)
    ap.add_argument("--min-c", type=int, required=True)
    ap.add_argument("--S", type=int, required=True)
    ap.add_argument("--W", type=int, required=True)
    ap.add_argument("--I", type=int, required=True)
    ap.add_argument("--S2", type=int, required=True)
    ap.add_argument("--W2", type=int, required=True)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--out-dir", required=True)
    a = ap.parse_args()
    Path(a.out_dir).mkdir(parents=True, exist_ok=True)
    tasks = [(a.exe, a.N, a.F, a.T, a.Z, a.min_r, a.min_c, a.S, a.W, a.I, a.S2, a.W2, i, a.out_dir) for i in range(a.W2)]
    t0 = time.perf_counter()
    done, tot_fin, cpu = 0, 0, 0.0
    print(f"Launching {a.W2} sub-chunks for chunk {a.I} at L{a.S2} on {a.workers} workers -> {a.out_dir}", flush=True)
    with ProcessPoolExecutor(max_workers=a.workers) as ex:
        for fut in as_completed([ex.submit(run_sub, t) for t in tasks]):
            idx, st, nfin, dt = fut.result()
            done += 1
            cpu += dt
            if nfin > 0:
                tot_fin += nfin
                print(f"  [!!! FOUND !!!] s{idx:03d}: nfinal={nfin}", flush=True)
            if done % 8 == 0 or done == a.W2 or st.startswith("ERR"):
                print(f"  SubProgress: {done}/{a.W2} | wall={time.perf_counter()-t0:.1f}s | cpu={cpu:.1f}s | found={tot_fin} | last=s{idx:03d}({st},{dt:.1f}s)", flush=True)
    print(f"SUB ALL DONE: {done}/{a.W2}, found={tot_fin}, wall={time.perf_counter()-t0:.1f}s, cpu={cpu/3600:.3f}h")

if __name__ == "__main__":
    main()
