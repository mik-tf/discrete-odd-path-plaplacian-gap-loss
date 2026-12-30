PYTHON ?= python3
MDTEXPDF ?= mdtexpdf
PAPER_PDF := discrete-odd-path-plaplacian-gap-loss.pdf

.PHONY: all check c99 figures pdf lean sums verify-sums clean

all: check c99 figures pdf

check: results/verify_odd_paths.txt results/crosscheck_p3.txt results/c99_cert_local.txt

results/verify_odd_paths.txt: code/verify_odd_paths.py code/common.py
	@mkdir -p results
	$(PYTHON) -B $< > $@
	@tail -n 1 $@

results/crosscheck_p3.txt: code/crosscheck_p3.py code/common.py
	@mkdir -p results
	$(PYTHON) -B $< > $@
	@tail -n 1 $@

c99: results/c99_cert_local.txt

results/c99_cert_local.txt: code/certify_p3.c code/build_c99.sh
	@mkdir -p results
	bash code/build_c99.sh > $@
	@head -n 3 $@

figures:
	$(PYTHON) -B code/make_figures.py

pdf: $(PAPER_PDF) intro/intro.pdf

$(PAPER_PDF): paper.md $(wildcard figures/*.png)
	$(MDTEXPDF) convert --read-metadata $< $@

intro/intro.pdf: intro/intro.md $(wildcard intro/figures/*.png)
	cd intro && $(MDTEXPDF) convert --read-metadata intro.md intro.pdf

lean:
	cd lean && lake exe cache get && lake build && lake env lean AxiomsCheck.lean && for m in DiscreteOddPathGap.Defs DiscreteOddPathGap.Bracket DiscreteOddPathGap.Mechanism; do lake env leanchecker "$$m" || exit 1; done

sums:
	find LICENSE LICENSE-paper.md paper.md $(PAPER_PDF) PROVENANCE.md Makefile intro code figures lean/DiscreteOddPathGap lean/DiscreteOddPathGap.lean lean/Challenge.lean lean/AxiomsCheck.lean lean/lakefile.lean lean/lean-toolchain lean/lake-manifest.json results -maxdepth 3 -type f ! -name SHA256SUMS ! -name '*.pyc' ! -name 'c99_cert_local.txt' | LC_ALL=C sort | xargs sha256sum > results/SHA256SUMS

verify-sums:
	sha256sum -c --quiet results/SHA256SUMS

clean:
	rm -f $(PAPER_PDF) intro/intro.pdf
