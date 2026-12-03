# Verification ledger

## Full-project build

The project pins Lean 4.37.0-rc1 and Mathlib revision
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The
[compilation order](BUILD_ORDER.md) records the source inventory, local
dependency graph, and topological order. The [verifier](verify-project.py)
requires Python 3.11 or later and a Lake workspace with the pinned
dependencies available.

```sh
./verify-project.py
```

The verifier checks the Lake roots and recorded graph, cleans the local package,
builds each module in order, checks each generated `.olean`, and runs the default
Lake build. The dependency build directories are retained. It then imports the
whole project and checks each project-owned declaration for transitive axioms.

The clean ordered build and the default Lake build passed for all 23 modules.
Each project module produced an `.olean` in `.lake/build/lib/lean`.
The initial audit driver needed an explicit type on its declaration count.
The corrected driver audited 329 project declarations on those same clean
artifacts. The only transitive axioms allowed by the audit were `propext`,
`Classical.choice`, and `Quot.sound`. The build reported existing linter
warnings.

After the Section 3 additions, the changed modules and the default Lake build
passed again. The final audit checked 368 project declarations with the
same axiom allowlist.

## Smooth test-space audit

The local import graph shows that the two concrete test-space definitions
have no consumers in other modules. Within `MazyaNecessity`, the concrete
energy, directional capacity, `rho`, `necessity`, and `rho_finite` all use
the corrected definition. Within `MazyaDirectTarget`, `energy`, `cap`,
the strong and weak bounds, and their consequences all use that module's
corrected test space. This includes the compact-cutoff construction,
finiteness, necessity, scaling, and both weak-capacity implications.

## Mathematical status

| Module | Verified result |
| --- | --- |
| `MazyaDirectTarget` | The corrected smooth compactly supported test space, finite energy and capacity, necessity, and the exact implications between capacity and the weak bound. |
| `MazyaDirectTesting` | The exact Section 3 `RestrictedTestingGoal` through the maximal estimate, doubling scales, Cotlar, finite atomic cancellation and approximation, interpolation, and duality. The bound depends on the dimension and growth exponent through the declared constant. |
| `MazyaDirectBesselKernel`, `MazyaConvolutionEnergy`, `MazyaDirectWeightedBessel` | Kernel size, difference estimates, symmetry, measurability, positivity, the Fourier quadratic form for bounded integrable inputs, and the concrete application of restricted testing. The application takes ball growth and diagonal testing as inputs. |
| `MazyaDirectCapacityGrowth`, `MazyaDirectCapacityTesting` | Ball growth for translates of a fixed compact support template and the diagonal testing constant `4 * A.toReal`, derived from capacity domination. These discharge the weighted operator application's two inputs. |
| `MazyaDirectSobolevFourier`, `MazyaDirectBesselDensity`, `MazyaDirectRestrictedEnergy` | Fourier symbols for the test derivatives and Bessel energy, density of the real Bessel test images in Lebesgue `L²`, and both Fourier dual estimates for square-integrable real densities. |
| `MazyaDirectLocalStrong`, `MazyaDirectLocalTruncation` | Density-independent strong bounds on translated compact supports, and monotone removal of the density bound on unit balls. |
| `MazyaDirectCutoffs`, `MazyaDirectLocalization` | Cutoff product and energy estimates, localization by averaging over centers, and the exact dimension-uniform `QuantitativeGoal`. The proof includes the zero-capacity-bound case. Averaging uses Tonelli and Haar translation invariance in place of the manuscript's lattice sum. |
| `MazyaDirectFourierCapacity` | The Fourier-to-capacity implication with constant `J`, the capacity-to-Fourier implication with constant `4*A`, and the strong-to-Fourier implication with the original squared strong constant. The bounded density limit uses dominated convergence for the Fourier integral and Fatou's lemma. |
| `MazyaDirectSobolevNorm`, `MazyaProblem60` | The exact `Problem60Goal`, an equivalent formulation using the conventional ordered-coordinate Sobolev norm, and the explicit criterion for the last coordinate in Maz'ya's Problem 60. |

The older `energy_bound_conditional_T1` is a conditional theorem. The direct
proof establishes `restrictedTesting`, `quantitative`, and `problem60`
from their stated hypotheses. Their axiom printouts list only `propext`,
`Classical.choice`, and `Quot.sound`.

The question in the original paper is the last-coordinate multiplier
inequality with the `W²,²` norm on smooth compactly supported tests and
dimension greater than three. The source uses that norm, while the manuscript
uses the Bessel norm. `sobolevEnergy_comparison` proves the comparison and
`problem60_last_coordinate` applies it to the actual coordinate in the
question. [Maz'ya's original problem, §7.6](https://link.springer.com/content/pdf/10.1007%2Fs00020-018-2460-8.pdf#page=31)

## Targeted verification of the completed development

The current `BUILD_ORDER.md` records the import graph and all 50 modules.
Changed modules and their dependents were compiled in dependency order using
one `lean -j1` process at a time. The session used a temporary artifact
overlay above the existing dependency artifacts. The editor Lean server was
left stopped. A fresh clean rebuild of all 50 modules was deferred for this
pass.

To check the axioms of an already built project without rebuilding, run

```sh
./verify-project.py --audit-only
```

Add `--olean-overlay PATH` when the targeted checks wrote updated artifacts to
a separate directory. The default verifier invocation still performs a clean
full-project build and audit.

The final freshness pass recompiled 24 modules in topological order, starting
with the three Section 3 sources newer than their cached artifacts and
continuing through every dependent. The audit-only pass imported all 50
modules and checked 804 project declarations against the axiom allowlist.
It passed. The current sources also passed `git diff --check`.

## Fresh manual compilation

A subsequent serial run compiled all 50 project modules from source in an
empty temporary artifact directory, with the standard project build directory
excluded from the Lean search path. It reused the pinned external dependency
artifacts. The axiom audit passed for all 804 project declarations.

Run `./verify-project.py --manual-report COMPILATION_REPORT.md` to reproduce
the compilation and audit without invoking `lake build`. The
[compilation report](COMPILATION_REPORT.md) lists the result, elapsed time,
and peak memory for every module.

## Lebesgue-measurable coefficients

`problem60_last_coordinate_lebesgue` and `problem60_sobolev_lebesgue`
assume `AEMeasurable a volume`, the measurability condition for completed
Lebesgue measure. The proof transfers all four bounds to a Borel
representative by almost-everywhere equality and preserves their constants.

The serial build compiled the first 48 modules from source. After correcting
three pointwise rewrites in the new proof, the final theorem and its root
import compiled serially with those fresh dependencies. The full axiom
audit passed for 812 project declarations.

A subsequent clean manual compilation passed for all 50 modules in a single
serial run, including the Lebesgue-measurable theorem. The audit again passed
for 812 declarations. See the updated [compilation report](COMPILATION_REPORT.md).
