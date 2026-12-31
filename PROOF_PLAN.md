# Proof Plan — Anthony (2026), arXiv:2612.47375v1

Mapping of every numbered result and key in-text claim in `sources/Fourier_Determination_ArXiv_Anthony.tex` to Lean modules in `Anthony2026/`.

| Paper item | TeX lines | Target module | Dependencies / notes |
|---|---:|---|---|
| Boolean cube, $\chi_S$, $c_S(f)$, $\widehat{f}(S)$, orthogonality, Fourier inversion | 75–210 | `Anthony2026/BooleanCube.lean` | Unconditional (Mathlib) |
| Degree-$d$ Chow vector $\mathcal{C}_d(f)$, $[f]_d$, rival, $D_B(f)$, $\mathrm{td}(f)$ | 166–220 | `Anthony2026/BooleanCube.lean` | Unconditional |
| Opposite-vertices example ($D_B(f) = 2$ for $n \ge 2$) | 200–218 | `Anthony2026/BooleanCube.lean` | Unconditional |
| Generalized Chow theorem ($D_B(f) \le \mathrm{td}(f)$ and $[-1,1]$-determination) | 220–268 | `Anthony2026/BooleanCube.lean` | Unconditional |
| Lemma 4.1 (`lem:faces`, opposite-face restriction bounds) | 1439–1549 | `Anthony2026/MedianConcentration.lean` | Unconditional |
| Recurrence (4.1) (`eq:recur`) | 1550–1590 | `Anthony2026/MedianConcentration.lean` | Unconditional |
| **Theorem 2** (`thm:B`, $\Pr(D_n > d+1) \le \Pr(D_n > d)^2$, $q_{n+1} - q_n \in \{0,1\}$, doubly exponential tails) | 406–420, 1591–1790 | `Anthony2026/MedianConcentration.lean` | Unconditional |
| Congruence (2.1) (`eq:cong`) | 500–530 | `Anthony2026/BinomialAsymptotics.lean` | Unconditional |
| Identity (2.2) (`eq:A`, $A_{n,d} = \frac{n}{2}\binom{n-1}{d}$) | 531–565 | `Anthony2026/BinomialAsymptotics.lean` | Unconditional |
| Local asymptotic (2.3) (`eq:local`) | 566–630 | `Anthony2026/BinomialAsymptotics.lean` | Unconditional (Mathlib Stirling) |
| Definitions of $s, \ell_n, R, u_n$ and rounding bounds (2.4) (`eq:round`) | 631–696 | `Anthony2026/BinomialAsymptotics.lean` | Unconditional |
| Hoeffding inequality for Rademacher sums, weighted count $W_m \le 3^m 2^{A_{n,d}}$ | 700–915 | `Anthony2026/ChowCounting.lean` | Unconditional |
| **Proposition 2.1** (`prop:many`) and $\Pr(D_n \ge \ell_n) \to 1$ | 698–956 | `Anthony2026/ChowCounting.lean` | Unconditional |
| **Lemma A.2** (`lem:face-det`, $(\det P)^2 \ge 2^r \det Q_+ \det K_- \det Q_- \det K_+$) | 1880–2115 | `Anthony2026/LatticeDeterminant.lean` | Unconditional |
| **Theorem A.1** (`thm:lattice`, semistability of $L_{n,k}$) | 1839–1879, 2116–2530 | `Anthony2026/LatticeDeterminant.lean` | Unconditional |
| $\det L_{n,k} = 2^{A_{n,k}}$ and $\det \Lambda_d = 2^{A_{n,d}}$ | 2531–2582 | `Anthony2026/LatticeDeterminant.lean` | Unconditional |
| Expectation identity (3.1) (`eq:expectation`) and lattice bound | 957–1107 | `Anthony2026/RivalCounting.lean` | Unconditional |
| **Lemma 3.1** (`lem:weighted`) | 1108–1295 | `Anthony2026/RivalCounting.lean` | Explicit hypothesis: Regev–Stephens-Davidowitz Reverse Minkowski |
| Location (3.2) (`eq:location`) and **Theorem 1** (`thm:A`) | 338–346, 1296–1375 | `Anthony2026/RivalCounting.lean` | Explicit hypothesis: Reverse Minkowski |
| **Corollary 1.1** (`cor:gap`) | 358–364 | `Anthony2026/RivalCounting.lean` | Explicit hypotheses: Reverse Minkowski + Anthony (1995, 2026) threshold degree |
