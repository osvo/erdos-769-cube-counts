# Which numbers of cubes occur in a three-dimensional dissection?

Juan Camilo Osorio-Oviedo · 31 December 2026

[Manuscript](paper/cube.pdf) · [LaTeX](paper/cube.tex) · [Primary replay](replay.py) · [Lean scope](lean/README.md)

For arbitrary positive real axis-parallel homothetic cubes, the complete set of counts consists of

```text
1, 8, 15, 20, 22, 27, 29, 34, 36, 38, 39, 41, 43, 45, 46
```

together with **every integer at least 48**. The first value denotes the trivial dissection.

This repository gives a computer-assisted proof of the table in [OEIS A014544](https://oeis.org/A014544) and [A353935](https://oeis.org/A353935). [Dean Hickerson](https://oeis.org/A014544/a014544.txt) identified the five exclusions 31, 32, 42, 44 and 47 that suffice. The table circulated long before this calculation. [Ivaj](https://github.com/Ivaj1/erdos-769-cube-dissection/blob/4f4565859d1b8fc33e2d70772e3c6db16c37f970/SOLUTION.md) already presented an argument for the unrestricted 47 exclusion and the resulting threshold. We give Ivaj precedence for that claim. Our proof proceeds without any prior impossibility input. Relative to [Erdős 769](https://erdosproblemaday.com/problem/769) the scope is **partial**, since the result treats dimension three. See [Erdős (1974), Section II, page 199](https://www.renyi.hu/~p_erdos/1974-27.pdf#page=3).

## Reproduce the calculation

Use a clean checkout, Python 3.10 or later, and a Linux x86-64 C++20 environment with GCC, the standard library and the GCC sanitizers. Tested with GCC 13.3 on Ubuntu 24.04. The primary replay needs only the standard Python library. All work directories in the examples must be new.

```sh
python3 replay.py --records
python3 replay.py --full --work full-run --jobs 4
```

The first command checks the two posted records, including scale, geometry, orbit expansion, costs, closure, ordering and masks. **The second command is the exclusion computation.** It regenerates the entire planar list and every spatial result from the source files. The number of jobs limits concurrent spatial processes. One is sufficient. The fixed set of 32 ranges splits unevenly because a single representative can dominate a run. Allow hours on a single core. The program writes logs and temporary files only under the specified work directory.

Use the compiler flags in [replay.py](replay.py). Keep assertions enabled in C++ and Python. An abort, a missing final marker, an exception or an incomplete range invalidates that execution.

## Reading the proof and code

| Manuscript | Source and role |
| --- | --- |
| Sections 1–2 | [replay.py](replay.py), function `audit`, checks closure of the finite set under refinement through 47. [Lean](lean) verifies all constructions and the reduction to a minimal counterexample. |
| Section 3 | [faces.cpp](src/faces.cpp) handles the initial face, its planar symmetries and the trivial exception. [count.cpp](src/count.cpp), method `solve`, uses the six supporting planes of each later component. |
| Section 4 | [sweep.hpp](src/sweep.hpp), methods `visit` and `place`, implement the rightmost trough and its branches. [linear.hpp](src/linear.hpp) handles affine expressions, elimination and strict signs. The primary enumeration uses integer arithmetic throughout. |
| Section 5 | [panel.hpp](src/panel.hpp) builds, normalizes and lifts footprints. The function `remove_face` refines the grid and erases whole cubes. [region.hpp](src/region.hpp) splits components and encodes grid symmetries. [count.cpp](src/count.cpp) combines the counts. |
| Section 6 | [region.hpp](src/region.hpp), methods `intervals` and `lower`, give the line integral and interval bounds. |
| Section 7 | [replay.py](replay.py) checks process status, full range coverage and equality of every record. |

[roots.txt](certificate/roots.txt) has 9,152 lines. A row begins with cost, number of squares and denominator. Each successive triple gives the lower-left coordinates and side as integer numerators. Indices start at zero. The eight symmetries and the trivial square recover 71,715 oriented records. The largest denominator of an initial face is 42, obtained by enumeration.

[masks.txt](certificate/masks.txt) gives the index, initial number of squares and a decimal bit mask. Bit k refers to the **total** number of cubes. Zero means no count survived. A bit is only a candidate after pruning. Its presence makes no claim about the number of tilings. All 933 nonzero masks have bits among the displayed counts.

## Additional cross-checks

```sh
python3 replay.py --controls --work small-run
python3 replay.py --networks --work electrical-run
```

The controls compare small integer solutions with an independent grid filler, check rational output geometry, test 262,143 nonempty subsets of a 3 by 3 by 2 grid, and test the lower bound on random dyadic cubings with deletions. The optional [network program](controls/networks.cpp) sweeps horizontal levels, modelling each square by a unit conductance. It solves for the levels and reconstructs each accepted geometry. Its floating-point prefilter requires an extended-precision `long double`. Only the primary integer program is used in the proof. The posted records also matched a separate spatial implementation in the research runs. That implementation is unnecessary for the replay and is not included.

## Roles and verification

Juan Camilo Osorio-Oviedo directed the project and suggested methodological sources. OpenAI Codex developed the mathematics and the code, ran local checks and prepared the manuscript. Separate AI contexts performed critical reviews and the network calculation. No human verification or peer review is claimed. Lean verifies the specific lemmas in the [formalization scope](lean/README.md). Neither the planar and spatial search nor the complete theorem is certified by Lean.
