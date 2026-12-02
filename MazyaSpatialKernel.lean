import MazyaKernelDifference

/-! Lift the verified scalar estimates to Euclidean space. -/
noncomputable section
namespace Mazya60.Bessel

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def spatialKernel {n : ℕ} (i : Fin n) (x : E n) : ℝ :=
  scalarKernel n ‖x‖ (x i)

theorem coordinate_abs_le {n : ℕ} (i : Fin n) (x : E n) :
    abs (x i) ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x i)

theorem coordinate_sq_le {n : ℕ} (i : Fin n) (x : E n) :
    (x i)^2 ≤ ‖x‖^2 := by
  have h := coordinate_abs_le i x
  have hm := mul_nonneg (sub_nonneg.mpr h)
    (add_nonneg (norm_nonneg x) (abs_nonneg (x i)))
  nlinarith only [hm, sq_abs (x i)]

theorem spatial_kernel_even {n : ℕ} (i : Fin n) (x : E n) :
    spatialKernel i (-x) = spatialKernel i x := by
  unfold spatialKernel scalarKernel secondIntegrand
  simp [neg_sq]

theorem spatial_kernel_size {n : ℕ} (hn : 2 < n) (i : Fin n)
    (x : E n) (hx : x ≠ 0) :
    abs (spatialKernel i x) ≤
      (2 * (4 * Real.pi) ^ (-(n : ℝ) / 2)) *
        ((8 : ℝ) ^ (((n : ℝ) - 2) / 2) *
          Real.Gamma (((n : ℝ) - 2) / 2)) * ‖x‖ ^ (2 - (n : ℝ)) := by
  exact scalar_kernel_size n hn (norm_pos_iff.mpr hx) (coordinate_sq_le i x)

theorem spatial_kernel_difference {n : ℕ} (hn : 2 < n) (i : Fin n)
    (x y : E n) (hx : x ≠ 0) (hxy : ‖x-y‖ ≤ ‖x‖/2) :
    abs (spatialKernel i x - spatialKernel i y) ≤
      differenceConstant n * ‖x-y‖ * (‖x‖/2)^(1-(n:ℝ)) := by
  apply scalar_kernel_local_difference n hn (norm_pos_iff.mpr hx)
    (norm_nonneg _) hxy (coordinate_abs_le i x) (coordinate_abs_le i y)
  · exact abs_norm_sub_norm_le x y
  · simpa using coordinate_abs_le i (x-y)

end Mazya60.Bessel

#print axioms Mazya60.Bessel.spatial_kernel_even
#print axioms Mazya60.Bessel.spatial_kernel_size
#print axioms Mazya60.Bessel.spatial_kernel_difference
