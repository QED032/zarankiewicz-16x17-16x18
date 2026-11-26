# Two exact Zarankiewicz numbers and an upper bound at 16 × 19

**Permanent Zenodo Archive DOI:** [`10.5281/zenodo.24553293`](https://doi.org/10.5281/zenodo.24553293)

For binary matrices avoiding an all-one 3 × 3 submatrix, this package establishes **$z(16,17;3,3)=132$**, **$z(16,18;3,3)=137$** and **$z(16,19;3,3)\le143$**. A known 142-edge construction leaves one edge of uncertainty in the third rectangle. The paper gives the canonical augmentation, its degree constraints, and the division of the proof between Lean and exhaustive enumeration. [Manuscript](paper/main.tex) · [142-edge construction](https://doi.org/10.5281/zenodo.23637633)

## Verify the release

Run from this directory with Python 3.10 or later. The default command uses the standard library.

~~~sh
python verify_all.py
python verify_all.py --with-lean
python src/deletion_table.py
~~~

| Gate | What it checks |
|---|---|
| 1 | Shape, binary entries, weight and all row and column triples for the 132- and 137-edge witnesses. |
| 2 | All 924 six-row supports of a new column are blocked by the 103-edge 12 × 17 matrix. Collins et al., Table 4 supplies the extremal value and uniqueness of this matrix up to isomorphism. |
| 3 | Every SHA-256 entry, exact search header, worker residue, depth counter and zero solution footer in the five proof archives. Node totals and timings reconcile with the reports. The separate 64-way replay of worker 68 agrees at all 20 levels in nodes, candidates and prefix-adjusted nauty calls. |
| 4 | Minimum-line deletion propagates the three upper bounds to the requested neighboring rectangles. The standalone deletion-table command reproduces the full literature comparison, printing each old and new bound. |

The optional Lean command uses the pinned Lean 4.36.0 toolchain. If Lake is absent it prints a skip. A successful Lean run prints the axiom-check result for 91 public theorems. The underlying commands in the Lean directory are **lake build** and **lake env lean CheckAxioms.lean**. [Lean source](lean/)

## Exhaustive upper bounds

Here $F$ is the number of generated rows and $N$ is the row-mask width. All five terminal counts are zero. Each row below reproduces its archived report.

| Proof directory | $F\times N$ | $T$ | Row/column floors | Partition | Logs | Canonical nodes | Reported nauty calls | Reported CPU-h |
|---|---:|---:|---:|---|---:|---:|---:|---:|
| [16x17_T133](proofs/16x17_T133/AUDIT_REPORT.json) | 17 × 16 | 133 | 5 / 7 | L4 | 320 | 7,664,592,261 | 10,999,924,899 | 45.253 |
| [T140](proofs/T140/AUDIT_REPORT.json) | 16 × 18 | 140 | 8 / 7 | 119 L3 + 64 L5 for worker 15 | 183 | 817,312,017 | 1,290,097,615 | 5.504 |
| [T139](proofs/T139/AUDIT_REPORT.json) | 16 × 18 | 139 | 7 / 6 | L4 | 240 | 819,332,118 | 1,292,020,835 | 6.108 |
| [T138](proofs/T138/AUDIT_REPORT.json) | 16 × 18 | 138 | 6 / 5 | L4 | 480 | 1,215,654,909 | 1,690,227,286 | 8.704 |
| [16x19_T144](proofs/16x19_T144/AUDIT_REPORT.json) | 19 × 16 | 144 | 7 / 5 | 319 L4 + 64 L6 for worker 106 | 383 | 23,002,631,904 | 29,630,859,649 | 117.319 |
| **Total as reported** | | | | | **1,606** | **33,519,523,209** | **44,903,130,284** | **182.888** |

The timings sum the workers' C clock measurements. Summing the raw logs gives 658,399.3 seconds (182.89 hours). The three width-18 reports retain one worker's nauty count on each split frontier. Accounting for every worker's local calls, with shared incoming calls counted once, gives **44,903,164,245**. This difference affects only the call statistic.

An exact-weight counterexample suffices because deleting ones preserves freeness. This justifies the final ceiling $Z[F]=T$. The run at 138 alone excludes every counterexample to the upper bound 137. The run at 133 uses elementary convex counting and Collins et al., Table 4. The run at 144 uses both exact results and the deletion consequence $z(15,19)\le139$ of Collins's $z(15,18)\le132$.

Both transposed runs use $N=16$. Historical Knuth samples suggested approximately 235- and 3,750-fold differences between the estimated sizes of the exploratory configurations. The prefix ceilings differ between configurations and from production. A second experiment gave ratios of 24.54 and 43.31. Both comparisons are sampling estimates with high variance. [Historical inputs and outputs](benchmarks/history/) · [Second experiment](benchmarks/)

## Deletion bounds and the Ramsey consequence

| Dimensions | Upper bounds, in column order |
|---|---|
| $m=16$, $n=20,21,22$ | 150, 157, 164 |
| $m=17$, $n=17,18,19$ | **140**, 145, 151 |
| $m=18$, $n=18,19$ | **153**, 159 |
| $m=19$, $n=19,20$ | **167**, 175 |
| $m=n=20$ | **184** |

Closing the Collins and Amaro baseline under line deletion, transposition and monotonicity, then adding the three new bounds, improves 28 cells for $16\le m\le20$, $m\le n\le23$, and 42 for $8\le m\le n\le24$. The latter counts each rectangle once up to transposition. The script uses the archived CSV's **UB_lit** field. [Baseline](refs/amaro_literature.csv) · [Closure calculation](src/deletion_table.py)

The four diagonal bounds apply directly to OEIS A350304. Adding one gives bounds **141, 154, 168, 185** for the forcing thresholds in A001198. At order 17, $2\cdot74+140=288<289$ completes the edge-count argument proposed by Collins et al. for $b(2,2,3)=17$. Rowshan and Gholami previously proved that equality. [A350304](https://oeis.org/A350304) · [A001198](https://oeis.org/A001198) · [Collins et al.](https://arxiv.org/abs/1604.01257) · [Rowshan and Gholami](https://arxiv.org/abs/2108.03572)

## Formal scope and replay

The project contains **125 named Lean theorems** (91 public, 34 private). Lean checks the witnesses, exact-weight reduction, transposition, pruning inequalities, deletion bounds, the extension obstruction and its conditional classification argument. The public axiom audit uses only **propext**, **Quot.sound** and **Classical.choice**, with zero placeholders or native decision proofs. The exact-value theorems explicitly take the C enumeration upper bounds as hypotheses.

To build the enumerator, first reconstruct `src/orderly_z1618.c` from J. Amaro's upstream `orderly.c` and our unified patch `src/DIFF_FROM_AMARO.patch`, then compile with nauty 2.9.3 (`NAUTY` pointing to your configured nauty directory). [nauty distribution](https://pallini.di.uniroma1.it/)

~~~sh
python src/apply_patch.py
cc -O3 -std=gnu11 -DWORDSIZE=64 -DMAXN=WORDSIZE -I"$NAUTY" \
  src/orderly_z1618.c "$NAUTY/nauty.c" "$NAUTY/nautil.c" \
  "$NAUTY/naugraph.c" "$NAUTY/schreier.c" "$NAUTY/naurng.c" -lm -o orderly_z1618
./orderly_z1618 18 16 138 18,36,38,44,54,61,69,78,85,94,101,108,116,124,132,138 \
  -R 6 -C 5 -s 4 480 120
~~~

This replays worker 120 in the 138 archive. For other workers, use that report's $N,F,T,Z$ and floors, followed by **-s level workers index**. For a second split append **-s2 level workers index**. Select a fresh output directory when starting a new proof with either dispatcher, since they resume from existing completion markers. Proof runs use the default full-depth mode. The historical launch records distinguish those runs from separate **-L** prefix probes. A log header omits the depth-stop option, so source replay provides a stronger check than reading headers alone. In a fresh compilation audit one primary chunk from each archive reproduced its entire archived output except for timing. [Patch from upstream](src/DIFF_FROM_AMARO.patch) · [Reconstruct script](src/apply_patch.py) · [Primary dispatcher](src/run_orderly_parallel.py) · [Subchunk dispatcher](src/run_s2_subchunks.py)

## Attribution and licensing

The generator derives from J. Amaro's **orderly.c**. Both the original source and the literature CSV match the linked upstream revision after line-ending normalization. Because the upstream repository has no license file, this public package distributes only our original unified diff (`src/DIFF_FROM_AMARO.patch`) and a checksum-verified reconstruction script (`src/apply_patch.py`), without redistributing upstream C source files. The nauty library is distributed separately by its authors. The MIT license covers original code contributions; upstream materials retain their respective rights. The original manuscript and proof data are offered under CC BY 4.0. AI assistance is disclosed in the manuscript. [Upstream revision](https://github.com/joaoamaro70/zarankiewicz/tree/d9ce644d9e6f25d242493fc4f97cb71fc4ad844d) · [MIT license](LICENSE) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
