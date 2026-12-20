# Zero-Two and Zero-Three-Halves Laws for Cosine Functions, and Pisier's Semigroup Theorem on $K$-Convexity

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25460601.svg)](https://doi.org/10.5281/zenodo.25460601)

Paper, Lean 4 formalisation, and deterministic numerical stand by Dmitry Serikov.

## Overview

This repository brings together two quantitative norm-gap phenomena in normed algebras and normed-space geometry, both verified in Lean 4 (Lean `v4.36.0`, Mathlib `v4.36.0`):

1. **Zero-$3/2$ and zero-two laws for cosine functions and Chebyshev sequences.** For a map $C \colon \mathbb{R} \to \mathcal{A}$ satisfying d'Alembert's equation $C(t+s)+C(t-s)=2C(t)C(s)$ and $C(0)=1$ in any real normed algebra (with no continuity, measurability, or completeness hypothesis), we prove that $\limsup_{t\downarrow 0}\|C(t)-1\| < 2$ if and only if $C(t)\to 1$ in norm; when $\mathcal{A}$ is complete, $C(t)=\sum_{n\ge 0} t^{2n}a^n/(2n)!$ for a unique bounded generator $a \in \mathcal{A}$ (and for incomplete $\mathcal{A}$, $a$ lies in the completion $\widehat{\mathcal{A}}$). By contrast, for the discrete Chebyshev sequence $T_n(a)$ of a single element (or under dyadic doubling alone in a real seminormed algebra), the sharp threshold is $3/2$, attained at $a = -\tfrac12\cdot 1$ when $\|1\|=1$ ($\theta = 2\pi/3$). Diagonal cosine families on $\ell^2(\mathbb{N})$ and $\ell^2(\mathbb{R})$ show that the threshold $2$ cannot be included even for strongly continuous families on a Hilbert space.
2. **Pisier's equivalence between $B$-convexity and $K$-convexity.** Following Pisier (*Ann. of Math.* **115** (1982), 375–392), we formalise both directions of the theorem that a normed space $X$ over $\mathbb{R}$ or $\mathbb{C}$ (with no completeness assumption) is $B$-convex if and only if it is $K$-convex, with explicit constants throughout. On $L^2(\{\pm 1\}^m; X)$, $B$-convexity of $X$ with parameters $(k,\eta)$ yields the dimension-free polynomial defect $\|(1-P_t)^k\| \le 2^k - \beta/2$ for the Walsh–Poisson noise semigroup $P_t = e^{-t\mathcal{N}}$, hence a uniform one-point inverse bound $\|(1+P_t)^{-1}\| \le k\,2^k/\beta$. Passing to the uniform completion $\widehat{X}$ (which inherits $(k,\eta)$-$B$-convexity by closedness of the finite union of the $2^k$ sign-shortening sets) and to the rotational complexification on $\widehat{X} \times \widehat{X}$ without any loss in constants yields a dimension-free right half-plane resolvent estimate $|\lambda|\,\|(\lambda+\mathcal{N})^{-1}\| \le M = 1 + 2\pi k\,2^k/\beta$, analytic boundedness $\|P_z\| \le 2e M^2$ on a sector around $(0,\infty)$ via a vertical Bromwich integral and imaginary-time Taylor series, discrete root-of-unity isolation of the first Walsh chaos $\mathrm{Rad}_1$, and isometric pullback from $\widehat{X}$ back to $X$.

## Repository layout

- `paper/cosine_norm_gap_and_pisier_semigroup.pdf` (and `.tex`, `references.bib`): self-contained manuscript.
- `CosineNormGapAndPisier/`: 15 Lean 4 modules collected in `CosineNormGapAndPisier.lean`, audited by `AxiomAudit.lean` (347 public declarations).
- `scripts/verify_cosine_and_pisier.py`: deterministic numerical verification stand writing `scripts/cosine_and_pisier_verification.json`.

## Formalised modules

| Module | Content |
|---|---|
| `CosineSequenceThreeHalves` | Chebyshev sequences $T_n(a)$ in real normed algebras: quantitative dyadic contraction, $\sup_{k\ge 0}\|1 - T_{2^k}(a)\| < 3/2 \iff a = 1$, and sharpness at $a = -1/2$. |
| `CosineFunction` | Algebraic theory of d'Alembert's equation in unital rings (evenness, commutation of values, $C(nt)=T_n(C(t))$, doubling and tripling identities) and the local zero-$3/2$ law in real seminormed algebras without completeness. |
| `CosineSharpness` | Diagonal cosine families on $\ell^p(\iota)$ and $\ell^\infty(\iota)$: strong continuity for $p < \infty$, attainment of $\|C(t)-1\|=2$ along $\pi/k \downarrow 0$ on $\ell^2(\mathbb{N})$ and for all $t \ne 0$ on $\ell^2(\mathbb{R})$. |
| `CosineBoundedGenerator` | Equivalence of norm convergence $C(t)\to 1$ at $0$, the power-series representation $\sum_{n\ge 0} t^{2n}a^n/(2n)!$, and $O(t^2)$ behaviour near $0$; everywhere-defined bounded generator for operator cosine functions. |
| `CosineZeroTwo` | Dirichlet circle-avoidance lemma, spectral-radius gap theorem for Chebyshev values, square-root fixed-point contraction, isometric lifting to the Banach-algebra completion, and the local and global zero-two laws in arbitrary real normed algebras without completeness or continuity assumptions. |
| `BConvexAverage` | $B$-convexity, the quadratic sign-average inequality with $\beta(k,\eta)=\min(3\eta/2^{k+2}, \eta^2/(4k^2))$, and dimension-free lifting to $L^2(\Omega; X)$. |
| `CommutingProjectionDefect` | Norm bound $\|\prod_{i=1}^k (1 - P_i)\| \le 2^k - \eta$ for commuting contractive idempotents on a $(k,\eta)$-$B$-convex space, and extension to convex combinations. |
| `WalshPoissonSemigroup` | Walsh characters and projections, coordinate averages, the noise operator $N_r$ and semigroup $P_t$, uniform defect $\|(1-P_t)^k\| \le 2^k - \beta/2$, and uniform inverse bound $\|(1+P_t)^{-1}\| \le k\,2^k/\beta$. |
| `NoiseComplexTime` | Complex-time family $z \mapsto P_z$, semigroup law and $2\pi i$-periodicity, number operator $\mathcal{N}$, explicit Walsh-multiplier resolvent $R(\lambda)=(\lambda+\mathcal{N})^{-1}$ on $\{\operatorname{Re}\lambda > 0\}$, and the algebraic and Bochner block identities. |
| `HalfPlaneResolvent` | Dimension-free half-plane estimate $|\lambda|\,\|R(\lambda)\| \le 1 + 2\pi k\,2^k/\beta$, proved by splitting around $1 + P_{t_0}$ at $t_0 = \pi/|\operatorname{Im}\lambda|$ rather than expanding a Neumann series in $e^{-t_0\operatorname{Re}\lambda}P_{t_0}$. |
| `SectorBound` | Vertical-line Bromwich representation of $\mathcal{N}^n P_t$ via Fourier inversion (staying strictly inside $\{\operatorname{Re}\lambda > 0\}$ without continuing $R(\mu)$ across $i\mathbb{R}\setminus\{0\}$ onto left-half-plane Hankel rays), derivative bounds, and imaginary-time Taylor series yielding $\|P_z\| \le 2e M^2$ on a sector of half-angle $\arctan(1/(2(1+M)))$. |
| `FirstChaosIsolation` | Exact finite average of $P_{a - i\vartheta_j}$ over $N$-th roots of unity ($N = \max(m,2)$) with symmetric angle representatives inside the sector, yielding $\|\mathrm{Rad}_1\| \le \exp(\pi/\tan\varphi_0)\,M_*$ for all $m \ge 0$. |
| `RotationalComplexification` | Rotational complexification $X_{\mathbb{C}} = X \times X$ with quadratic-mean norm: exact complex homogeneity, isometric real embedding, sharp comparison with the product norm, completeness transfer, and lossless transfer of the quadratic sign-average inequality. |
| `BConvexToKConvex` | Preservation of $(k,\eta)$-$B$-convexity under uniform completion, implication $B$-convex $\Rightarrow$ $K$-convex with constant $\exp(2\pi(1+M))\cdot 2e M^2$, and the full two-sided theorem `isBConvex_iff_isKConvex : IsBConvex X ↔ IsKConvex 𝕜 X` for every `[RCLike 𝕜]` and every normed space `X` (without assuming completeness). |
| `KConvexToBConvex` | Elementary converse $K$-convex $\Rightarrow$ $B$-convex (without completeness) with explicit parameters $(2^m, 1/(2\sqrt{3m}))$ for $m > 12K^2$, and two-sided $\sqrt{m}$ bounds for $\|\mathrm{Rad}_1\|$ on $\ell_1^{2^m}$. |

## Scope and limitations

- **Classical mathematics and non-optimal constants.** Both parts formalise classical results (Arendt, Schwenninger–Zwart, Chojnacki, Esterle in Part I; Pisier in Part II). Our aim is a self-contained treatment, with all main theorems machine-checked in Lean 4 and explicit constants written out end to end. Because the sector angle is extracted through the half-plane resolvent bound $M$, the resulting $K$-convexity bound $\exp(2\pi(1+M))\cdot 2e M^2$ is doubly exponential in the $B$-convexity index $k$, whereas keeping track of the index directly yields a singly exponential bound in the literature.
- **Auxiliary comparison bounds proved only in the manuscript.** The exact equality $\|\mathrm{Rad}_1\| = \mathbb{E}|S_m|$ on $L^2(\Omega_m; \ell_1^{2^m})$ (Lean formalises the two-sided bound $\sqrt{m/3} \le \|\mathrm{Rad}_1\| \le \sqrt{m}$) and the complex-interpolation and Khinchin–duality upper bounds for $L^2(\Omega_m; \ell_p^n)$ ($1 < p \le 2$) used as benchmarks in the numerical illustrations are proved in Section 18 of the paper and are not formalised in Lean.
- **Numerical illustrations.** In the verification script, suprema over $t > 0$ and operator norms on $\ell_p$-valued spaces for $p \notin \{1,2\}$ are computed by grid refinement and nonlinear power iteration and therefore furnish lower estimates of the true suprema, alongside exact rational evaluations for $\ell_1^{2^m}$.

## Building and auditing

```bash
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

`AxiomAudit.lean` verifies all 347 public declarations across the 15 modules. Every declaration depends exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool` or `Lean.trustCompiler`, and zero custom axioms.

## Running the numerical stand

```bash
python3 scripts/verify_cosine_and_pisier.py
```

Requires Python 3 with NumPy and SciPy. Uses a fixed seed (`20261215`), runs single-threaded, writes `scripts/cosine_and_pisier_verification.json`, and exits with code `0` when all 90 correctness checks pass.

## Licence

Apache-2.0; see `LICENSE`.
