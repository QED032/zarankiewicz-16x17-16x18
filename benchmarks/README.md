# Orientation experiment

Each text file contains stdout from one run of the released search implementation in Knuth estimation mode. All four runs used 4,096 walks and seed 1, selected before inspecting the estimates. Each walk multiplies the numbers of children encountered along its sampled branch. The program averages these products by depth. Summing the printed depth estimates gives the following results, with rounding inherited from the four-significant-digit output.

| Target | Width 16 | Other width | Other-width estimate | Ratio (other / 16) |
|---|---:|---:|---:|---:|
| 133 | 9.964e8 | 17 | 2.445e10 | 24.54 |
| 144 | 9.996e8 | 19 | 4.329e10 | 43.31 |

Precision is limited. Individual sampled levels have relative standard errors as high as 1.00. A zero estimate at a level can mean that no walk reached it. In the width-16 orientation the exhaustive counts are 7,664,592,261 and 23,002,631,904 nodes, respectively. The other orientations have only been sampled. The ratios compare the four specified search configurations and cannot be interpreted as measured running-time ratios.

## Inputs and commands

At width 16 the ceiling vectors and degree floors are the proof headers. Transposing exchanges the degree floors. At widths 17 and 19 the first six ceilings follow from the convex triple budget, and the seventh follows by one-column deletion from the width-16 or width-18 ceiling. Subsequent width-17 ceilings and the width-19 ceilings at depths 8 through 15 are listed as upper bounds in the accompanying literature CSV, except for the width-19 ceiling at depth 13, where this exploratory benchmark uses Fedorenko's bound 120. The exhaustive proof archives do not depend on the exploratory width-19 vector. [Literature CSV](../refs/amaro_literature.csv) and [Fedorenko's record](https://doi.org/10.5281/zenodo.23637633).

These are the four invocations, with the executable named as in the release build instructions.

~~~sh
./orderly_z1618 16 17 133 16,32,34,40,49,56,63,70,77,85,92,99,107,115,123,128,133 -R 5 -C 7 -e 4096 1
./orderly_z1618 17 16 133 17,34,36,42,52,58,66,74,81,90,96,103,110,118,126,133 -R 7 -C 5 -e 4096 1
./orderly_z1618 16 19 144 16,32,34,40,49,56,63,70,77,85,92,99,107,115,123,128,132,137,144 -R 7 -C 5 -e 4096 1
./orderly_z1618 19 16 144 19,38,40,46,57,64,72,81,89,98,106,114,120,130,139,144 -R 5 -C 7 -e 4096 1
~~~

The recorded binary was the local Windows build `build/orderly_14x19_s2.exe` (SHA-256 `80b914a4710b7237c4b5b9f1948d75d64c2dcbdf5a9befd63dc6a71480c97edd`). Its source file and the release copy of `orderly_z1618.c` have identical SHA-256 `daa007d7f56a51d48a8ec4199d6aac5b78eed542bcf9d29ea01d0375c963d558`. Cross-platform builds can produce different walks because the C library supplies the seeded pseudorandom sequence.
