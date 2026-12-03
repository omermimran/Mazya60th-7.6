# Lean compilation order

This table lists every project Lean source in topological order. The final column gives all direct local imports. Lean's `--src-deps` reads the import headers. Lake builds external dependencies from the pinned manifest.

| Order | Module | Source | Direct local imports |
| ---: | --- | --- | --- |
| 1 | `Mazya.Basic` | [`Mazya/Basic.lean`](Mazya/Basic.lean) | — |
| 2 | `MazyaBessel` | [`MazyaBessel.lean`](MazyaBessel.lean) | — |
| 3 | `MazyaDirectAllocation` | [`MazyaDirectAllocation.lean`](MazyaDirectAllocation.lean) | — |
| 4 | `MazyaTail` | [`MazyaTail.lean`](MazyaTail.lean) | — |
| 5 | `MazyaLayerCake` | [`MazyaLayerCake.lean`](MazyaLayerCake.lean) | — |
| 6 | `MazyaDirectGeometry` | [`MazyaDirectGeometry.lean`](MazyaDirectGeometry.lean) | — |
| 7 | `MazyaDirectInterpolation` | [`MazyaDirectInterpolation.lean`](MazyaDirectInterpolation.lean) | — |
| 8 | `MazyaDirectRestricted` | [`MazyaDirectRestricted.lean`](MazyaDirectRestricted.lean) | — |
| 9 | `MazyaDirectTarget` | [`MazyaDirectTarget.lean`](MazyaDirectTarget.lean) | — |
| 10 | `MazyaEnergy` | [`MazyaEnergy.lean`](MazyaEnergy.lean) | — |
| 11 | `MazyaLocalization` | [`MazyaLocalization.lean`](MazyaLocalization.lean) | — |
| 12 | `MazyaNecessity` | [`MazyaNecessity.lean`](MazyaNecessity.lean) | — |
| 13 | `MazyaWeakCapacity` | [`MazyaWeakCapacity.lean`](MazyaWeakCapacity.lean) | — |
| 14 | `MazyaKernelDifference` | [`MazyaKernelDifference.lean`](MazyaKernelDifference.lean) | `MazyaBessel` |
| 15 | `MazyaDirectMaximal` | [`MazyaDirectMaximal.lean`](MazyaDirectMaximal.lean) | `MazyaDirectGeometry`, `MazyaDirectRestricted`, `MazyaLayerCake` |
| 16 | `MazyaDirectSobolevFourier` | [`MazyaDirectSobolevFourier.lean`](MazyaDirectSobolevFourier.lean) | `MazyaDirectTarget` |
| 17 | `MazyaSpatialKernel` | [`MazyaSpatialKernel.lean`](MazyaSpatialKernel.lean) | `MazyaKernelDifference` |
| 18 | `MazyaDirectCotlar` | [`MazyaDirectCotlar.lean`](MazyaDirectCotlar.lean) | `MazyaDirectMaximal`, `MazyaTail` |
| 19 | `MazyaDirectBesselDensity` | [`MazyaDirectBesselDensity.lean`](MazyaDirectBesselDensity.lean) | `MazyaDirectSobolevFourier` |
| 20 | `MazyaDirectCapacityGrowth` | [`MazyaDirectCapacityGrowth.lean`](MazyaDirectCapacityGrowth.lean) | `MazyaDirectSobolevFourier` |
| 21 | `MazyaDirectSobolevNorm` | [`MazyaDirectSobolevNorm.lean`](MazyaDirectSobolevNorm.lean) | `MazyaDirectSobolevFourier` |
| 22 | `MazyaFourier` | [`MazyaFourier.lean`](MazyaFourier.lean) | `MazyaSpatialKernel` |
| 23 | `MazyaDirectAtomic` | [`MazyaDirectAtomic.lean`](MazyaDirectAtomic.lean) | `MazyaDirectAllocation`, `MazyaDirectCotlar`, `MazyaTail` |
| 24 | `MazyaDirectCutoffs` | [`MazyaDirectCutoffs.lean`](MazyaDirectCutoffs.lean) | `MazyaDirectSobolevFourier`, `MazyaFourier` |
| 25 | `MazyaHeatIntegrability` | [`MazyaHeatIntegrability.lean`](MazyaHeatIntegrability.lean) | `MazyaFourier` |
| 26 | `MazyaDirectApproximation` | [`MazyaDirectApproximation.lean`](MazyaDirectApproximation.lean) | `MazyaDirectAtomic` |
| 27 | `MazyaDirectBesselKernel` | [`MazyaDirectBesselKernel.lean`](MazyaDirectBesselKernel.lean) | `MazyaHeatIntegrability` |
| 28 | `MazyaHeatSliceFourier` | [`MazyaHeatSliceFourier.lean`](MazyaHeatSliceFourier.lean) | `MazyaHeatIntegrability` |
| 29 | `MazyaDirectApproximationCells` | [`MazyaDirectApproximationCells.lean`](MazyaDirectApproximationCells.lean) | `MazyaDirectApproximation` |
| 30 | `MazyaConvolutionEnergy` | [`MazyaConvolutionEnergy.lean`](MazyaConvolutionEnergy.lean) | `MazyaHeatSliceFourier` |
| 31 | `MazyaDirectWeakOne` | [`MazyaDirectWeakOne.lean`](MazyaDirectWeakOne.lean) | `MazyaDirectApproximationCells` |
| 32 | `MazyaDirectRestrictedEnergy` | [`MazyaDirectRestrictedEnergy.lean`](MazyaDirectRestrictedEnergy.lean) | `MazyaConvolutionEnergy`, `MazyaDirectBesselDensity`, `MazyaDirectSobolevFourier` |
| 33 | `MazyaDirectInterpolationInput` | [`MazyaDirectInterpolationInput.lean`](MazyaDirectInterpolationInput.lean) | `MazyaDirectApproximation`, `MazyaDirectApproximationCells`, `MazyaDirectAtomic`, `MazyaDirectInterpolation`, `MazyaDirectWeakOne` |
| 34 | `MazyaDirectInterpolationSplit` | [`MazyaDirectInterpolationSplit.lean`](MazyaDirectInterpolationSplit.lean) | `MazyaDirectApproximationCells`, `MazyaDirectInterpolation`, `MazyaDirectInterpolationInput`, `MazyaDirectWeakOne` |
| 35 | `MazyaDirectHardy` | [`MazyaDirectHardy.lean`](MazyaDirectHardy.lean) | `MazyaDirectInterpolation`, `MazyaDirectInterpolationInput`, `MazyaDirectInterpolationSplit` |
| 36 | `MazyaDirectHardyIntegral` | [`MazyaDirectHardyIntegral.lean`](MazyaDirectHardyIntegral.lean) | `MazyaDirectHardy`, `MazyaDirectInterpolation`, `MazyaDirectInterpolationInput`, `MazyaDirectInterpolationSplit` |
| 37 | `MazyaDirectPowerMoments` | [`MazyaDirectPowerMoments.lean`](MazyaDirectPowerMoments.lean) | `MazyaDirectHardy`, `MazyaDirectHardyIntegral`, `MazyaDirectInterpolation`, `MazyaDirectInterpolationInput`, `MazyaDirectInterpolationSplit` |
| 38 | `MazyaDirectStrongThreeHalves` | [`MazyaDirectStrongThreeHalves.lean`](MazyaDirectStrongThreeHalves.lean) | `MazyaDirectHardy`, `MazyaDirectHardyIntegral`, `MazyaDirectInterpolationInput`, `MazyaDirectInterpolationSplit`, `MazyaDirectPowerMoments` |
| 39 | `MazyaDirectDuality` | [`MazyaDirectDuality.lean`](MazyaDirectDuality.lean) | `MazyaDirectStrongThreeHalves` |
| 40 | `MazyaDirectSquareMoments` | [`MazyaDirectSquareMoments.lean`](MazyaDirectSquareMoments.lean) | `MazyaDirectDuality`, `MazyaDirectPowerMoments` |
| 41 | `MazyaDirectStrongTwo` | [`MazyaDirectStrongTwo.lean`](MazyaDirectStrongTwo.lean) | `MazyaDirectSquareMoments` |
| 42 | `MazyaDirectTesting` | [`MazyaDirectTesting.lean`](MazyaDirectTesting.lean) | `MazyaDirectStrongTwo`, `MazyaDirectTarget` |
| 43 | `MazyaDirectWeightedBessel` | [`MazyaDirectWeightedBessel.lean`](MazyaDirectWeightedBessel.lean) | `MazyaConvolutionEnergy`, `MazyaDirectBesselKernel`, `MazyaDirectTesting` |
| 44 | `MazyaDirectCapacityTesting` | [`MazyaDirectCapacityTesting.lean`](MazyaDirectCapacityTesting.lean) | `MazyaDirectRestrictedEnergy`, `MazyaDirectWeightedBessel`, `MazyaLayerCake` |
| 45 | `MazyaDirectFourierCapacity` | [`MazyaDirectFourierCapacity.lean`](MazyaDirectFourierCapacity.lean) | `MazyaDirectCapacityTesting` |
| 46 | `MazyaDirectLocalStrong` | [`MazyaDirectLocalStrong.lean`](MazyaDirectLocalStrong.lean) | `MazyaDirectCapacityGrowth`, `MazyaDirectCapacityTesting` |
| 47 | `MazyaDirectLocalTruncation` | [`MazyaDirectLocalTruncation.lean`](MazyaDirectLocalTruncation.lean) | `MazyaDirectLocalStrong` |
| 48 | `MazyaDirectLocalization` | [`MazyaDirectLocalization.lean`](MazyaDirectLocalization.lean) | `MazyaDirectCutoffs`, `MazyaDirectLocalTruncation` |
| 49 | `MazyaProblem60` | [`MazyaProblem60.lean`](MazyaProblem60.lean) | `MazyaDirectFourierCapacity`, `MazyaDirectLocalization`, `MazyaDirectSobolevNorm` |
| 50 | `Mazya` | [`Mazya.lean`](Mazya.lean) | `Mazya.Basic`, `MazyaProblem60` |
