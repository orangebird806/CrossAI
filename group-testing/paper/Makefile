OUT = ../output/pdf
TMP = ../tmp/pdfs
PAPERS = $(OUT)/pair-testing-zh.pdf $(OUT)/pair-testing-en.pdf
TEXFLAGS = -halt-on-error -interaction=nonstopmode -file-line-error -no-shell-escape
.PHONY: all figure
all: $(PAPERS)

$(OUT)/pair-testing-%.pdf: pair-testing-%.tex extensions-%.tex equality-%.tex core-9.pdf style.tex refs.tex blocks-13.pdf gap-profile.pdf
	mkdir -p $(OUT) $(TMP)
	xelatex $(TEXFLAGS) -output-directory=$(TMP) $< > $(TMP)/run-$*.txt
	xelatex $(TEXFLAGS) -output-directory=$(TMP) $< >> $(TMP)/run-$*.txt
	cp $(TMP)/pair-testing-$*.pdf $@

figure:
	python3 figure.py
	python3 gap_figure.py
	python3 core_figure.py
