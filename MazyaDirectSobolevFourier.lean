import MazyaDirectTarget
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Fourier transforms of coordinate derivatives of the concrete test functions. -/
open Set MeasureTheory
open scoped ENNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace BigOperators

noncomputable section
namespace Mazya60.DirectTarget

/-- Complexification of a smooth compactly supported real test. -/
def complexTest {n : ℕ} (u : Test n) : 𝓢(E n, ℂ) :=
  (u.2.2.comp_left Complex.ofRealCLM.map_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp u.2.1)

@[simp] theorem complexTest_apply {n : ℕ} (u : Test n) (x : E n) :
    complexTest u x = (u.1 x : ℂ) := rfl

/-- The Schwartz derivative realizes the coordinate derivative of the real test. -/
theorem complexTest_lineDeriv {n : ℕ} (u : Test n) (i : Fin n) (x : E n) :
    (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) (complexTest u) : 𝓢(E n, ℂ)) x =
      (D i u.1 x : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (Complex.ofRealCLM ∘ u.1) x (EuclideanSpace.single i 1) = _
  have hu := (u.2.1.differentiable (by simp) x).hasFDerivAt
  rw [(Complex.ofRealCLM.hasFDerivAt.comp x hu).fderiv]
  rfl

/-- The Fourier multiplier of the complexified coordinate derivative. -/
theorem fourier_complex_D {n : ℕ} (u : Test n) (i : Fin n) (ξ : E n) :
    𝓕 (fun x => (D i u.1 x : ℂ)) ξ =
      (2 * Real.pi * Complex.I) * ((ξ i : ℝ) : ℂ) * 𝓕 (complexTest u) ξ := by
  let v : E n := EuclideanSpace.single i 1
  have hv : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  have he := DFunLike.congr_fun (SchwartzMap.fourier_lineDerivOp_eq (complexTest u) v) ξ
  rw [SchwartzMap.fourier_coe, SchwartzMap.smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hv] at he
  have hleft : (LineDeriv.lineDerivOp v (complexTest u) : E n → ℂ) =
      fun x => (D i u.1 x : ℂ) := funext (complexTest_lineDeriv u i)
  rw [hleft] at he
  simpa [v, EuclideanSpace.inner_single_right, Complex.real_smul, mul_assoc] using he

/-- Differentiation preserves the corrected test space. -/
def derivativeTest {n : ℕ} (u : Test n) (j : Fin n) : Test n :=
  ⟨D j u.1, (u.2.1.fderiv_right (m := ∞) (by rfl)).clm_apply contDiff_const,
    u.2.2.mono' ((subset_tsupport _).trans
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j (1 : ℝ))))⟩

/-- Schwartz realization of the inhomogeneous second-order operator. -/
def complexL {n : ℕ} (u : Test n) : 𝓢(E n, ℂ) :=
  complexTest u - ∑ j : Fin n, complexTest (derivativeTest (derivativeTest u j) j)

@[simp] theorem complexL_apply {n : ℕ} (u : Test n) (x : E n) :
    complexL u x = (L u.1 x : ℂ) := by
  simp only [complexL, L, SchwartzMap.sub_apply, SchwartzMap.sum_apply,
    complexTest_apply, Complex.ofReal_sub, Complex.ofReal_sum]
  rfl

theorem fourier_complex_L {n : ℕ} (u : Test n) (ξ : E n) :
    𝓕 (complexL u) ξ =
      (1 + 4 * (Real.pi : ℂ)^2 * (‖ξ‖ : ℂ)^2) * 𝓕 (complexTest u) ξ := by
  have h (j : Fin n) :
      𝓕 (complexTest (derivativeTest u j)) ξ =
        (2 * Real.pi * Complex.I) * ((ξ j : ℝ) : ℂ) * 𝓕 (complexTest u) ξ := by
    exact
      fourier_complex_D u j ξ
  have hh (j : Fin n) :
      𝓕 (complexTest (derivativeTest (derivativeTest u j) j)) ξ =
        -(4 * (Real.pi : ℂ)^2 * ((ξ j : ℝ) : ℂ)^2 * 𝓕 (complexTest u) ξ) := by
    calc
      _ = (2 * Real.pi * Complex.I) * ((ξ j : ℝ) : ℂ) *
          𝓕 (complexTest (derivativeTest u j)) ξ := by
        exact
          fourier_complex_D (derivativeTest u j) j ξ
      _ = _ := by
        rw [h]
        linear_combination
          (4 * (Real.pi : ℂ)^2 * ((ξ j : ℝ) : ℂ)^2 * 𝓕 (complexTest u) ξ) *
          Complex.I_sq
  simp only [complexL, FourierTransform.fourier_sub, FourierTransform.fourier_sum,
    SchwartzMap.sub_apply, SchwartzMap.sum_apply, hh, Finset.sum_neg_distrib, sub_neg_eq_add]
  have hs : (‖ξ‖ : ℂ)^2 = ∑ j : Fin n, ((ξ j : ℝ) : ℂ)^2 := by
    exact_mod_cast EuclideanSpace.real_norm_sq_eq ξ
  rw [hs]
  simp only [add_mul, Finset.mul_sum, Finset.sum_mul]
  ring

/-- The symbol relating the directional derivative to the Bessel energy. -/
def derivativeMultiplier {n : ℕ} (i : Fin n) (ξ : E n) : ℂ :=
  ((2 * Real.pi * Complex.I) * ((ξ i : ℝ) : ℂ)) /
    (1 + 4 * (Real.pi : ℂ)^2 * (‖ξ‖ : ℂ)^2)

theorem fourier_complex_D_eq_multiplier {n : ℕ} (u : Test n) (i : Fin n) (ξ : E n) :
    𝓕 (complexTest (derivativeTest u i)) ξ = derivativeMultiplier i ξ * 𝓕 (complexL u) ξ := by
  have hp : 0 < 1 + 4 * Real.pi^2 * ‖ξ‖^2 := by positivity
  have hn : (1 + 4 * (Real.pi : ℂ)^2 * (‖ξ‖ : ℂ)^2) ≠ 0 := by exact_mod_cast hp.ne'
  rw [fourier_complex_L, derivativeMultiplier, ← mul_assoc, div_mul_cancel₀ _ hn]
  exact
    fourier_complex_D u i ξ

theorem norm_derivativeMultiplier_sq {n : ℕ} (i : Fin n) (ξ : E n) :
    ‖derivativeMultiplier i ξ‖^2 = symbol i ξ := by
  have hd : (1 + 4 * (Real.pi : ℂ)^2 * (‖ξ‖ : ℂ)^2) =
      ((1 + 4 * Real.pi^2 * ‖ξ‖^2 : ℝ) : ℂ) := by push_cast; rfl
  have hp : 0 ≤ 1 + 4 * Real.pi^2 * ‖ξ‖^2 := by positivity
  rw [derivativeMultiplier, hd, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
  simp only [Real.norm_eq_abs, Complex.norm_ofNat, div_pow, mul_pow, sq_abs, symbol]
  ring

/-- Plancherel expresses the manuscript's test energy using the Bessel operator. -/
theorem energy_eq_fourier_complex_L {n : ℕ} (u : Test n) :
    energy u = ENNReal.ofReal (∫ ξ : E n, ‖𝓕 (complexL u) ξ‖^2) := by
  rw [SchwartzMap.integral_norm_sq_fourier]
  have h : MemLp (complexL u : E n → ℂ) 2 := (complexL u).memLp 2
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x => sq_nonneg ‖complexL u x‖)]
  unfold energy
  congr 1
  ext x
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The manuscript's restricted transform is Mathlib's Fourier integral of the restricted density. -/
theorem restrictedTransform_eq_fourier {n : ℕ} (a : E n → ℝ)
    {K : Set (E n)} (hK : MeasurableSet K) (ξ : E n) :
    restrictedTransform a K ξ = 𝓕 (K.indicator fun x => ((a x)^2 : ℂ)) ξ := by
  rw [restrictedTransform, Real.fourier_eq', ← integral_indicator hK]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ K
    · simp [phase, hx, smul_eq_mul]
    · simp [hx]

end Mazya60.DirectTarget
#print axioms Mazya60.DirectTarget.fourier_complex_D

#print axioms Mazya60.DirectTarget.fourier_complex_L

#print axioms Mazya60.DirectTarget.norm_derivativeMultiplier_sq

#print axioms Mazya60.DirectTarget.fourier_complex_D_eq_multiplier
#print axioms Mazya60.DirectTarget.energy_eq_fourier_complex_L

#print axioms Mazya60.DirectTarget.restrictedTransform_eq_fourier
