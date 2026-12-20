figures = band.pdf cycle.pdf marks.pdf strip.pdf whole.pdf
sources = $(wildcard *.tex)

sudoku.pdf: $(sources) $(figures)
	latexmk -pdf -halt-on-error -interaction=nonstopmode sudoku.tex

%.pdf: %.asy style.asy
	asy -f pdf $<
