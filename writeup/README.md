# Counting Sudoku squares and rectangles

The [paper](sudoku.pdf) starts with the square (page 1), full-width
rectangles (page 2), and rectangles of whole boxes with both sides
variable (page 3). Section 14 proves the last formula. The final index
links to each numbered result.

## Build the paper

From this directory, run `make` with GNU Make, Asymptote (`asy`),
pdfLaTeX and `latexmk` on the path. On Debian, the relevant packages
include `asymptote`, `latexmk`, `texlive-latex-extra`, `texlive-fonts-recommended`
and `lmodern`. The figures are generated from the `.asy` files; their
shared drawing routines are in `style.asy`. To force regeneration, run
`make -B`.

## Reproduce the finite calculations

These are optional and not needed to typeset the PDF. With Python 3.10+
and the packages `sympy` and `python-flint` installed, run:

```sh
python3 check.py         # small grids, four-box counts, symmetry and full width
python3 correction.py    # uniform rectangle correction
python3 chkS.py 5        # Taylor coefficients by cell pattern
python3 chkK8.py 8       # square cumulant calculation
```

The scripts check finite computations, not analytic remainders. The
separate Lean development proves the square and uniform full-width
rectangle ratio limits, and [the two-sided theorem](../Sudoku/WholeAsymptotic.lean)
including the [dependence estimate](../Sudoku/WholeDependence.lean).
The higher-order cycle correction remains a paper result.
