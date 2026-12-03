# Lean compilation order

This table lists every project Lean source in topological order. The final column gives all direct local imports. Lean's `--src-deps` reads the import headers. Lake builds external dependencies from the pinned manifest.

| Order | Module | Source | Direct local imports |
| ---: | --- | --- | --- |
| 1 | `Mazya.Basic` | [`Mazya/Basic.lean`](Mazya/Basic.lean) | — |
| 2 | `MazyaBessel` | [`MazyaBessel.lean`](MazyaBessel.lean) | — |
| 3 | `MazyaDirectAllocation` | [`MazyaDirectAllocation.lean`](MazyaDirectAllocation.lean) | — |
| 4 | `MazyaTail` | [`MazyaTail.lean`](MazyaTail.lean) | — |
| 5 | `MazyaDirectGeometry` | [`MazyaDirectGeometry.lean`](MazyaDirectGeometry.lean) | — |
| 6 | `MazyaDirectInterpolation` | [`MazyaDirectInterpolation.lean`](MazyaDirectInterpolation.lean) | — |
| 7 | `MazyaDirectRestricted` | [`MazyaDirectRestricted.lean`](MazyaDirectRestricted.lean) | — |
| 8 | `MazyaLayerCake` | [`MazyaLayerCake.lean`](MazyaLayerCake.lean) | — |
| 9 | `MazyaDirectTarget` | [`MazyaDirectTarget.lean`](MazyaDirectTarget.lean) | — |
| 10 | `MazyaEnergy` | [`MazyaEnergy.lean`](MazyaEnergy.lean) | — |
| 11 | `MazyaLocalization` | [`MazyaLocalization.lean`](MazyaLocalization.lean) | — |
| 12 | `MazyaNecessity` | [`MazyaNecessity.lean`](MazyaNecessity.lean) | — |
| 13 | `MazyaWeakCapacity` | [`MazyaWeakCapacity.lean`](MazyaWeakCapacity.lean) | — |
| 14 | `Mazya` | [`Mazya.lean`](Mazya.lean) | `Mazya.Basic` |
| 15 | `MazyaKernelDifference` | [`MazyaKernelDifference.lean`](MazyaKernelDifference.lean) | `MazyaBessel` |
| 16 | `MazyaDirectMaximal` | [`MazyaDirectMaximal.lean`](MazyaDirectMaximal.lean) | `MazyaDirectGeometry`, `MazyaDirectRestricted`, `MazyaLayerCake` |
| 17 | `MazyaSpatialKernel` | [`MazyaSpatialKernel.lean`](MazyaSpatialKernel.lean) | `MazyaKernelDifference` |
| 18 | `MazyaDirectCotlar` | [`MazyaDirectCotlar.lean`](MazyaDirectCotlar.lean) | `MazyaDirectMaximal`, `MazyaTail` |
| 19 | `MazyaFourier` | [`MazyaFourier.lean`](MazyaFourier.lean) | `MazyaSpatialKernel` |
| 20 | `MazyaDirectAtomic` | [`MazyaDirectAtomic.lean`](MazyaDirectAtomic.lean) | `MazyaDirectAllocation`, `MazyaDirectCotlar`, `MazyaTail` |
| 21 | `MazyaHeatIntegrability` | [`MazyaHeatIntegrability.lean`](MazyaHeatIntegrability.lean) | `MazyaFourier` |
| 22 | `MazyaHeatSliceFourier` | [`MazyaHeatSliceFourier.lean`](MazyaHeatSliceFourier.lean) | `MazyaHeatIntegrability` |
| 23 | `MazyaConvolutionEnergy` | [`MazyaConvolutionEnergy.lean`](MazyaConvolutionEnergy.lean) | `MazyaHeatSliceFourier` |
