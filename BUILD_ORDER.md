# Lean compilation order

This table lists every project Lean source in topological order. The final column gives all direct local imports. Lean's `--src-deps` reads the import headers. Lake builds external dependencies from the pinned manifest.

| Order | Module | Source | Direct local imports |
| ---: | --- | --- | --- |
| 1 | `Mazya.Basic` | [`Mazya/Basic.lean`](Mazya/Basic.lean) | — |
| 2 | `MazyaBessel` | [`MazyaBessel.lean`](MazyaBessel.lean) | — |
| 3 | `MazyaDirectAllocation` | [`MazyaDirectAllocation.lean`](MazyaDirectAllocation.lean) | — |
| 4 | `MazyaTail` | [`MazyaTail.lean`](MazyaTail.lean) | — |
| 5 | `MazyaDirectCotlar` | [`MazyaDirectCotlar.lean`](MazyaDirectCotlar.lean) | — |
| 6 | `MazyaDirectGeometry` | [`MazyaDirectGeometry.lean`](MazyaDirectGeometry.lean) | — |
| 7 | `MazyaDirectInterpolation` | [`MazyaDirectInterpolation.lean`](MazyaDirectInterpolation.lean) | — |
| 8 | `MazyaDirectRestricted` | [`MazyaDirectRestricted.lean`](MazyaDirectRestricted.lean) | — |
| 9 | `MazyaDirectTarget` | [`MazyaDirectTarget.lean`](MazyaDirectTarget.lean) | — |
| 10 | `MazyaEnergy` | [`MazyaEnergy.lean`](MazyaEnergy.lean) | — |
| 11 | `MazyaLayerCake` | [`MazyaLayerCake.lean`](MazyaLayerCake.lean) | — |
| 12 | `MazyaLocalization` | [`MazyaLocalization.lean`](MazyaLocalization.lean) | — |
| 13 | `MazyaNecessity` | [`MazyaNecessity.lean`](MazyaNecessity.lean) | — |
| 14 | `MazyaWeakCapacity` | [`MazyaWeakCapacity.lean`](MazyaWeakCapacity.lean) | — |
| 15 | `Mazya` | [`Mazya.lean`](Mazya.lean) | `Mazya.Basic` |
| 16 | `MazyaKernelDifference` | [`MazyaKernelDifference.lean`](MazyaKernelDifference.lean) | `MazyaBessel` |
| 17 | `MazyaDirectAtomic` | [`MazyaDirectAtomic.lean`](MazyaDirectAtomic.lean) | `MazyaTail` |
| 18 | `MazyaDirectMaximal` | [`MazyaDirectMaximal.lean`](MazyaDirectMaximal.lean) | `MazyaDirectGeometry` |
| 19 | `MazyaSpatialKernel` | [`MazyaSpatialKernel.lean`](MazyaSpatialKernel.lean) | `MazyaKernelDifference` |
| 20 | `MazyaFourier` | [`MazyaFourier.lean`](MazyaFourier.lean) | `MazyaSpatialKernel` |
| 21 | `MazyaHeatIntegrability` | [`MazyaHeatIntegrability.lean`](MazyaHeatIntegrability.lean) | `MazyaFourier` |
| 22 | `MazyaHeatSliceFourier` | [`MazyaHeatSliceFourier.lean`](MazyaHeatSliceFourier.lean) | `MazyaHeatIntegrability` |
| 23 | `MazyaConvolutionEnergy` | [`MazyaConvolutionEnergy.lean`](MazyaConvolutionEnergy.lean) | `MazyaHeatSliceFourier` |
