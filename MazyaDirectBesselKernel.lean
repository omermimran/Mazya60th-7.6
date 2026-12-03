import MazyaHeatIntegrability

/-! The differentiated Bessel kernel in the variables and normalization of Section 3. -/
open MeasureTheory Set Metric
noncomputable section
namespace Mazya60.Bessel

/-- The two-variable Bessel kernel, with the diagonal set to zero. -/
def pairKernel {n : ℕ} (i : Fin n) (x y : E n) : ℝ :=
  if x = y then 0 else spatialKernel i (x-y)

theorem measurable_spatialKernel {n : ℕ} (i : Fin n) :
    Measurable (spatialKernel i) := by
  have hm := (Fourier.oscillatory_heat_measurable i (0 : E n)).stronglyMeasurable
  have h := (hm.integral_prod_right' (ν := (volume : Measure ℝ).restrict (Ioi 0))).measurable
  have he (x : E n) :
      (∫ s in Ioi (0:ℝ), Fourier.phase x (0 : E n) * Fourier.heatSlice i s x) =
        (spatialKernel i x : ℂ) := by
    have hp : Fourier.phase x (0 : E n) = 1 := by simp [Fourier.phase]
    simpa only [hp, one_mul] using Fourier.heat_integral i x
  simpa only [Function.comp_def, Function.uncurry_apply_pair, he, Complex.ofReal_re] using Complex.continuous_re.measurable.comp h

theorem measurable_pairKernel {n : ℕ} (i : Fin n) :
    Measurable (fun p : E n × E n => pairKernel i p.1 p.2) :=
  Measurable.ite (isClosed_eq continuous_fst continuous_snd).measurableSet
    measurable_const ((measurable_spatialKernel i).comp (measurable_fst.sub measurable_snd))

@[simp] theorem pairKernel_self {n : ℕ} (i : Fin n) (x : E n) : pairKernel i x x = 0 := by
  simp [pairKernel]

theorem pairKernel_symm {n : ℕ} (i : Fin n) (x y : E n) :
    pairKernel i x y = pairKernel i y x := by
  by_cases h : x = y
  · subst y; rfl
  · rw [pairKernel, pairKernel, if_neg h, if_neg (Ne.symm h),
      ← neg_sub x y, spatial_kernel_even]

/-- One dimension-dependent constant for both kernel estimates. -/
def pairKernelConstant (n : ℕ) : ℝ :=
  (2 * (4 * Real.pi) ^ (-(n : ℝ) / 2)) *
      ((8 : ℝ) ^ (((n : ℝ) - 2) / 2) * Real.Gamma (((n : ℝ) - 2) / 2)) +
    differenceConstant n * (2:ℝ)^(n-2+1)

private theorem sizeConstant_nonneg {n : ℕ} (hn : 2 < n) :
    0 ≤ (2 * (4 * Real.pi) ^ (-(n : ℝ) / 2)) *
      ((8 : ℝ) ^ (((n : ℝ) - 2) / 2) * Real.Gamma (((n : ℝ) - 2) / 2)) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have := (Real.Gamma_pos_of_pos (show 0 < ((n:ℝ)-2)/2 by linarith)).le
  positivity

private theorem differenceConstant_nonneg {n : ℕ} (hn : 2 < n) :
    0 ≤ differenceConstant n := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have h₁ := (Real.Gamma_pos_of_pos (show 0 < (n:ℝ)/2 by linarith)).le
  have h₂ := (Real.Gamma_pos_of_pos (show 0 < (n:ℝ)/2+1 by linarith)).le
  unfold differenceConstant
  positivity

theorem pairKernelConstant_nonneg {n : ℕ} (hn : 2 < n) : 0 ≤ pairKernelConstant n :=
  add_nonneg (sizeConstant_nonneg hn) (mul_nonneg (differenceConstant_nonneg hn) (by positivity))

theorem pairKernel_size {n : ℕ} (hn : 2 < n) (i : Fin n) {x y : E n} (hxy : x ≠ y) :
    |pairKernel i x y| ≤ pairKernelConstant n / (dist x y)^(n-2) := by
  have he : (2:ℝ)-(n:ℝ) = -((n-2 : ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    ring
  have h := spatial_kernel_size hn i (x-y) (sub_ne_zero.mpr hxy)
  rw [he, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← dist_eq_norm,
    ← div_eq_mul_inv] at h
  rw [pairKernel, if_neg hxy]
  refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact le_add_of_nonneg_right (mul_nonneg (differenceConstant_nonneg hn) (by positivity))

theorem pairKernel_regular {n : ℕ} (hn : 2 < n) (i : Fin n) {x z y : E n}
    (hxy : x ≠ y) (hxz : dist x z ≤ dist x y/2) :
    |pairKernel i x y - pairKernel i z y| ≤
      pairKernelConstant n * dist x z / (dist x y)^(n-2+1) := by
  have hp : 0 < dist x y := dist_pos.mpr hxy
  have hzy : z ≠ y := by
    intro h
    subst z
    linarith
  have he : (1:ℝ)-(n:ℝ) = -((n-2+1 : ℕ):ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    ring
  have hnrm : ‖(x-y)-(z-y)‖ = dist x z := by
    rw [dist_eq_norm, show (x-y)-(z-y) = x-z by abel]
  have h := spatial_kernel_difference hn i (x-y) (z-y) (sub_ne_zero.mpr hxy)
    (by rwa [hnrm, ← dist_eq_norm])
  rw [hnrm, ← dist_eq_norm, he, Real.rpow_neg (by positivity), Real.rpow_natCast,
    ← div_eq_mul_inv, div_pow, div_div_eq_mul_div] at h
  simp only [pairKernel, if_neg hxy, if_neg hzy]
  refine h.trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sizeConstant_nonneg hn)) dist_nonneg

end Mazya60.Bessel
#print axioms Mazya60.Bessel.pairKernel_size
#print axioms Mazya60.Bessel.pairKernel_regular
