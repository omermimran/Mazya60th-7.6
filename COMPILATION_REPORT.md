# Manual Lean compilation report

Lean toolchain: `leanprover/lean4:v4.37.0-rc1`

Project artifacts start in an empty temporary directory. Only external dependency artifacts are reused. Modules run serially with `lean -j1`.

| # | Module | Result | Seconds | Peak RSS (KiB) |
| --: | --- | --- | ---: | ---: |
| 1 | `Mazya.Basic` | Pass | 0.30 | 331892 |
| 2 | `MazyaBessel` | Pass | 7.47 | 4698428 |
| 3 | `MazyaDirectAllocation` | Pass | 3.46 | 2853728 |
| 4 | `MazyaTail` | Pass | 5.49 | 4692132 |
| 5 | `MazyaLayerCake` | Pass | 5.80 | 4698744 |
| 6 | `MazyaDirectGeometry` | Pass | 3.55 | 2785584 |
| 7 | `MazyaDirectInterpolation` | Pass | 4.08 | 4652972 |
| 8 | `MazyaDirectRestricted` | Pass | 5.06 | 4679688 |
| 9 | `MazyaDirectTarget` | Pass | 5.59 | 2538316 |
| 10 | `MazyaEnergy` | Pass | 4.63 | 4676780 |
| 11 | `MazyaLocalization` | Pass | 3.80 | 4639016 |
| 12 | `MazyaNecessity` | Pass | 4.49 | 4661452 |
| 13 | `MazyaWeakCapacity` | Pass | 4.72 | 4669812 |
| 14 | `MazyaKernelDifference` | Pass | 12.66 | 4621036 |
| 15 | `MazyaDirectMaximal` | Pass | 5.09 | 4597896 |
| 16 | `MazyaDirectSobolevFourier` | Pass | 9.31 | 2652740 |
| 17 | `MazyaSpatialKernel` | Pass | 4.28 | 4569100 |
| 18 | `MazyaDirectCotlar` | Pass | 17.23 | 4693300 |
| 19 | `MazyaDirectBesselDensity` | Pass | 6.20 | 2646612 |
| 20 | `MazyaDirectCapacityGrowth` | Pass | 19.84 | 2657372 |
| 21 | `MazyaDirectSobolevNorm` | Pass | 3.40 | 2633296 |
| 22 | `MazyaFourier` | Pass | 5.19 | 4594180 |
| 23 | `MazyaDirectAtomic` | Pass | 12.39 | 4676392 |
| 24 | `MazyaDirectCutoffs` | Pass | 20.34 | 4639668 |
| 25 | `MazyaHeatIntegrability` | Pass | 6.43 | 4614236 |
| 26 | `MazyaDirectApproximation` | Pass | 11.96 | 4637696 |
| 27 | `MazyaDirectBesselKernel` | Pass | 5.11 | 4591796 |
| 28 | `MazyaHeatSliceFourier` | Pass | 9.92 | 4644440 |
| 29 | `MazyaDirectApproximationCells` | Pass | 5.58 | 4592044 |
| 30 | `MazyaConvolutionEnergy` | Pass | 13.24 | 4615844 |
| 31 | `MazyaDirectWeakOne` | Pass | 5.93 | 4606792 |
| 32 | `MazyaDirectRestrictedEnergy` | Pass | 20.75 | 4644200 |
| 33 | `MazyaDirectInterpolationInput` | Pass | 6.88 | 4623500 |
| 34 | `MazyaDirectInterpolationSplit` | Pass | 4.49 | 4587204 |
| 35 | `MazyaDirectHardy` | Pass | 5.01 | 4604376 |
| 36 | `MazyaDirectHardyIntegral` | Pass | 5.21 | 4598200 |
| 37 | `MazyaDirectPowerMoments` | Pass | 5.59 | 4601360 |
| 38 | `MazyaDirectStrongThreeHalves` | Pass | 6.50 | 4602520 |
| 39 | `MazyaDirectDuality` | Pass | 5.28 | 4596712 |
| 40 | `MazyaDirectSquareMoments` | Pass | 5.44 | 4608260 |
| 41 | `MazyaDirectStrongTwo` | Pass | 5.61 | 4595260 |
| 42 | `MazyaDirectTesting` | Pass | 7.73 | 4612648 |
| 43 | `MazyaDirectWeightedBessel` | Pass | 5.62 | 4610340 |
| 44 | `MazyaDirectCapacityTesting` | Pass | 6.17 | 4605764 |
| 45 | `MazyaDirectFourierCapacity` | Pass | 9.64 | 4652564 |
| 46 | `MazyaDirectLocalStrong` | Pass | 8.43 | 4637836 |
| 47 | `MazyaDirectLocalTruncation` | Pass | 4.64 | 4572884 |
| 48 | `MazyaDirectLocalization` | Pass | 6.25 | 4612524 |
| 49 | `MazyaProblem60` | Pass | 3.95 | 4573224 |
| 50 | `Mazya` | Pass | 3.47 | 4518368 |

Compiled all 50 project modules from source.

Axiom audit passed. Audited 812 project declarations
