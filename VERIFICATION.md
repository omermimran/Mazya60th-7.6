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

| Part | Verified or available | Remaining |
| --- | --- | --- |
| Test space | Both concrete definitions use `ContDiff ℝ ∞` and compact support. The Euclidean target has a smooth admissible cutoff on each compact set, finite test energy, and finite capacity. | Identify the Bessel energy with an equivalent conventional `W²,²` norm. |
| Capacity and weak bounds | `MazyaDirectTarget` proves strong-to-capacity, strong-to-weak, weak-to-capacity, capacity-to-weak, and local square integrability from finite capacity domination. The graph has no local imports of either concrete test-space module. | Restricted Fourier duality and strong sufficiency. |
| Kernel | The differentiated Bessel kernel has size and difference estimates, is integrable, and has the stated Fourier multiplier. The convolution energy identity is proved for Schwartz inputs. | Extend the energy calculation to the actual weighted operator. |
| Section 3.1 | The modified maximal function is measurable and satisfies the real-radius comparison, subadditivity, bounded-density bound, and weak type `(1,1)` by Vitali covering. | The high/low split and weak type `(2,2)` transfer are proved for the concrete maximal operator under the two restricted input estimates. Derive those inputs for actual kernel indicators and integrate the resulting distribution bound. The Gram helpers still require the Gram representation as a hypothesis. |
| Section 3.2 | `ball_doubling_shell_sum` obtains the doubling radius from ball growth and positive initial mass. The finite change of truncated integrals, the dyadic far-field oscillation, and measurability of the supremum over all positive radii have checked proofs. The truncation and oscillation lemmas take kernel slice integrability as a hypothesis. | Derive slice integrability for the bounded-density kernel, assemble the local average estimate, and prove the pointwise and integrated Cotlar inequalities. |
| Sections 3.3–3.4 | Null spheres for Haar densities, finite prescribed-mass allocation, cell disjointness, and preservation of the union are proved. A mass-matched atom and cell satisfy the pointwise cancellation estimate and the integrated exterior estimate under growth, size, and regularity. The intervening annulus has a separate size bound. | Sum the error for the finite family, use Cotlar for signed testing, prove weak type for the atomic potential, and pass to functions by atomic approximation. |
| Section 3.5 | The power integrals and scalar interpolation calculations are available. | Distribution estimates for functions, Fubini, and the duality and interpolation steps yielding strong `L²`. |

The propositions `RestrictedTestingGoal`, `QuantitativeGoal`, and
`Problem60Goal` in `MazyaDirectTarget` remain open. The older
`energy_bound_conditional_T1` explicitly takes a testing theorem as a
hypothesis and is separate from the direct proof.
