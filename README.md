# Counting grandchildren in branching time: an exponential gap between GCTL* and Counting-CTL*

[Zenodo DOI](https://doi.org/10.5281/zenodo.25738224)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Bianco–Mogavero–Murano, Section 9, p. 25:50](https://www.fabiomogavero.com/publications/jarticles/2012/bmm%28tocl12%29.pdf#page=50). Every Counting-CTL* equivalent of the graded two-step test needs all thresholds 2 through g. Lean proves the exponential lower bound already from agreement on the test trees. The all-model constructions and the profile theorem are on paper.

[Bianco–Mogavero–Murano，第 9 节，25:50](https://www.fabiomogavero.com/publications/jarticles/2012/bmm%28tocl12%29.pdf#page=50)。分级两步测试的每个 Counting-CTL* 等价式均须含 2 至 g 的所有阈值。Lean 证明仅在证据树族上一致即蕴含指数下界。全模型上的上界构造与计数刻画为纸面证明。

## Verification

Lean 4.36.0 with local Mathlib, one module and 18 standard-axiom checks. Indexed state/path syntax, path matching, strong-next prefix classes, mandatory thresholds and explicit bit bound. The all-model constructions and profile theorem are paper proofs.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [ACM TOCL 13(3), Article 25 (2012) · Bianco–Mogavero–Murano, Section 9, p. 25:50, unnumbered conjecture](https://www.fabiomogavero.com/publications/jarticles/2012/bmm%28tocl12%29.pdf#page=50)
- [Moller–Rabinovich, Information and Computation 184 (2003), Section 1.3](https://www.math.tau.ac.il/~rabinoa/count.pdf#page=4)
- [Aminof–Murano–Rubin, Information and Computation 262 (2018)](https://doi.org/10.1016/j.ic.2018.05.001)
- [TOCL manuscript, Section 9, p. 53](https://www.cs.utexas.edu/~tocl/a/tocl-2010-0006-mogavero.pdf#page=53)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
