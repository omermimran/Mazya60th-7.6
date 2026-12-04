# Maz’ya Problem 60 in Lean 4

This repository gives a Lean-verified Fourier-energy criterion for the Sobolev
multiplier inequality in [Maz’ya’s Problem 60, §7.6][mazya]. The main theorem
is [`Mazya60.DirectTarget.problem60_last_coordinate_lebesgue`][main].

## The result

Let $n>3$ and let $a\colon\mathbb R^n\to\mathbb R$ be Lebesgue measurable.
There is a finite constant $c$ such that

$$
\|a\,\partial_{x_n}u\|_{L^2(\mathbb R^n)}
\le c\|u\|_{W^{2,2}(\mathbb R^n)}
\quad\text{for every } u\in C_c^\infty(\mathbb R^n;\mathbb R)
$$

if and only if $a\in L^2_{\mathrm{loc}}$ and there is a finite $J$ such that,
for every compact $K\subset\mathbb R^n$,

$$
\int_{\mathbb R^n}
\frac{4\pi^2\xi_n^2}{(1+4\pi^2|\xi|^2)^2}
\left|\widehat{\mu_K}(\xi)\right|^2\,d\xi
\le J\,\mu_K(\mathbb R^n),
\qquad d\mu_K=\mathbf 1_K |a|^2\,dx.
$$

The Fourier transform uses the phase $e^{-2\pi i x\cdot\xi}$. Lean expresses
Lebesgue measurability as `AEMeasurable a volume`. The proof shows that
replacing the coefficient by an almost-everywhere equal Borel representative
preserves the bounds and their constants. The Sobolev estimate is encoded
in squared form. See the [target definitions](MazyaDirectTarget.lean) and
the [Sobolev norm comparison](MazyaDirectSobolevNorm.lean).

## Proof map

| Entry point | What it establishes |
| --- | --- |
| [`problem60_sobolev_lebesgue`][main] | Equivalence of the strong Sobolev estimate, Fourier testing, weak trace estimate, and directional capacity bound. |
| [`restrictedTesting`](MazyaDirectTesting.lean) | The quantitative restricted-testing theorem from the direct argument, using maximal estimates, Cotlar’s inequality, atomic approximation, interpolation, and duality. |
| [`MazyaDirectWeightedBessel.lean`](MazyaDirectWeightedBessel.lean) | The weighted Bessel kernel and its positive Fourier quadratic form. |
| [`MazyaDirectFourierCapacity.lean`](MazyaDirectFourierCapacity.lean) | The quantitative implications among Fourier testing, capacity domination, and the strong bound. |
| [`quantitative`](MazyaDirectLocalization.lean) | The global capacity-to-strong bound with a constant depending only on dimension. |

The mathematical specification is *A Fourier-Energy and Capacitary
Characterization of Directional Sobolev Multipliers*, Version 2. The
[verification ledger](VERIFICATION.md) describes the proof and its scope,
including the localization by averaging translated cutoffs.

## Reproduce verification

Install Lean through Elan and use Python 3.11 or later. The repository pins
Lean `v4.37.0-rc1` and the Mathlib revision in
[`lake-manifest.json`](lake-manifest.json). From the directory containing
`lakefile.toml`, obtain the pinned dependency artifacts if needed:

```sh
lake exe cache get
```

Then run the serial verifier:

```sh
./verify-project.py --manual-report COMPILATION_REPORT.md
```

The verifier compiles one project module at a time with `lean -j1`, writes
project artifacts to a fresh temporary directory, and audits transitive
axioms. It reuses the compiled external dependencies. See the
[compilation report](COMPILATION_REPORT.md) for per-module time and peak
memory and the [build order](BUILD_ORDER.md) for the import graph.

The recorded fresh serial run compiled all **50** project modules. The audit
checked **812** declarations against the allowlist `propext`,
`Classical.choice`, and `Quot.sound`.

## Axiom declaration

The final theorem’s transitive axiom dependencies are:

- `propext` — propositional extensionality
- `Classical.choice` — classical choice
- `Quot.sound` — soundness of quotient types

The audit found no `sorryAx` or custom axioms among the project declarations.
To inspect the final theorem in a Lean file with the project built, use:

```lean
import MazyaProblem60

#print axioms Mazya60.DirectTarget.problem60_last_coordinate_lebesgue
```

## AI assistance and verification status

OpenAI’s ChatGPT and Codex were used in developing and checking parts of the
proof, drafting and revising text, and writing and debugging Lean code and
verification scripts. The Lean kernel checks the formal statements and
proofs in this repository. The compilation report records machine verification.
Independent mathematical review of the manuscript is a separate step.

## Reference

V. Maz’ya, *Seventy Five (Thousand) Unsolved Problems in Analysis and Partial
Differential Equations*, Integral Equations and Operator Theory **90** (2018),
article 25, §7.6, Problem 60. [Original problem][mazya]

[main]: MazyaProblem60.lean
[mazya]: https://link.springer.com/content/pdf/10.1007%2Fs00020-018-2460-8.pdf#page=31
