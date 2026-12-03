import MazyaDirectCapacityGrowth
import MazyaDirectCapacityTesting

/-! Deduce a strong test estimate from the weighted Bessel operator estimate. -/
open Set MeasureTheory
open scoped ENNReal NNReal FourierTransform ComplexInnerProductSpace SchwartzMap

noncomputable section
namespace Mazya60.DirectTarget

private theorem quadratic_of_square_bound {n : ℕ} (ν : Measure (E n)) [IsFiniteMeasure ν]
    (f g : E n → ℝ) (hf : Measurable f) (hg : Measurable g)
    {M N H : ℝ} (hfB : ∀ x, |f x| ≤ M) (hgB : ∀ x, |g x| ≤ N)
    (hH : 0 < H) (h : (∫ x, (g x)^2 ∂ν) ≤ H^2 * ∫ x, (f x)^2 ∂ν) :
    (∫ x, f x * g x ∂ν) ≤ H * ∫ x, (f x)^2 ∂ν := by
  have hM := (abs_nonneg (f 0)).trans (hfB 0)
  have hN := (abs_nonneg (g 0)).trans (hgB 0)
  have hff : Integrable (fun x => (f x)^2) ν := by
    simpa only [pow_two] using Direct.direct_bounded_mul_integrable ν f f hf hf hM hM hfB hfB
  have hgg : Integrable (fun x => (g x)^2) ν := by
    simpa only [pow_two] using Direct.direct_bounded_mul_integrable ν g g hg hg hN hN hgB hgB
  have hfg := Direct.direct_bounded_mul_integrable ν f g hf hg hM hN hfB hgB
  have hp : 0 ≤ ∫ x, (g x - H * f x)^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have he : (∫ x, (g x - H * f x)^2 ∂ν) =
      (∫ x, (g x)^2 ∂ν) - (2 * H) * (∫ x, f x * g x ∂ν) +
        H^2 * (∫ x, (f x)^2 ∂ν) := by
    calc
      _ = ∫ x, ((g x)^2 - (2*H)*(f x*g x)) + H^2*(f x)^2 ∂ν := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          change (g x - H*f x)^2 = _
          ring
      _ = (∫ x, (g x)^2 - (2*H)*(f x*g x) ∂ν) +
          ∫ x, H^2*(f x)^2 ∂ν :=
        integral_add (hgg.sub (hfg.const_mul (2*H))) (hff.const_mul (H^2))
      _ = _ := by
        have hh : (∫ x, (g x)^2 - (2*H)*(f x*g x) ∂ν) =
            (∫ x, (g x)^2 ∂ν) - ∫ x, (2*H)*(f x*g x) ∂ν :=
          integral_sub hgg (hfg.const_mul (2*H))
        rw [hh, integral_const_mul, integral_const_mul]
  rw [he] at hp
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2 * H by positivity)).mp
  nlinarith only [h, hp]

/-- A square estimate for the weighted kernel action implies the corresponding
directional test estimate with the same norm bound. -/
theorem directional_strong_of_weighted_action {n : ℕ} (hn : 2 < n) (i : Fin n)
    (w : E n → ℝ≥0) (hw : Measurable w) {B : ℝ} (hB : 0 ≤ B)
    (hwb : ∀ x, (w x : ℝ) ≤ B) (ν : Measure (E n)) [IsFiniteMeasure ν]
    (hν : ν = volume.withDensity (fun x => ↑(w x)))
    {H : ℝ} (hH : 0 < H)
    (h : ∀ f : E n → ℝ, Measurable f → (∃ M : ℝ, ∀ x, |f x| ≤ M) →
      (∫ x, (Direct.directApply ν (Bessel.pairKernel i) f x)^2 ∂ν) ≤
        H^2 * ∫ x, (f x)^2 ∂ν) :
    ∀ u : Test n, (∫ x, (D i u.1 x)^2 ∂ν) ≤ H * (energy u).toReal := by
  intro u
  let f := D i u.1
  have hf : Measurable f := (derivativeTest u i).2.1.continuous.measurable
  let F := complexTest (derivativeTest u i)
  let M := SchwartzMap.seminorm ℝ 0 0 F
  have hfb (x : E n) : |f x| ≤ M := by
    have hx := SchwartzMap.norm_le_seminorm ℝ F x
    change ‖complexTest (derivativeTest u i) x‖ ≤ M at hx
    rw [complexTest_apply, Complex.norm_real, Real.norm_eq_abs] at hx
    exact hx
  have hM := (abs_nonneg (f 0)).trans (hfb 0)
  let g := Direct.directApply ν (Bessel.pairKernel i) f
  have hk : Measurable (Function.uncurry (Bessel.pairKernel i)) := Bessel.measurable_pairKernel i
  have hg : Measurable g := Direct.directApply_measurable ν _ hk f hf
  have hνB : ν ≤ ENNReal.ofReal B • volume := by
    rw [hν, ← withDensity_const]
    apply withDensity_mono
    exact Filter.Eventually.of_forall fun x => by
      change (w x : ℝ≥0∞) ≤ (B.toNNReal : ℝ≥0∞)
      exact_mod_cast (show w x ≤ B.toNNReal by
        exact_mod_cast (hwb x).trans (Real.le_coe_toNNReal B))
  have hsize (x y : E n) : |Bessel.pairKernel i x y| ≤
      Bessel.pairKernelConstant n / (dist y x)^(n-2) := by
    rw [dist_comm]
    by_cases hxy : x = y
    · subst y
      simpa using (div_nonneg (Bessel.pairKernelConstant_nonneg hn)
        (pow_nonneg (dist_nonneg (x := x) (y := x)) (n-2)))
    · exact Bessel.pairKernel_size hn i hxy
  obtain ⟨B₀, hB₀, hrows⟩ :=
    Direct.bounded_density_kernel_rows (d := n-2) (by omega) ν B _
      hB (Bessel.pairKernelConstant_nonneg hn) hνB _ hk hsize
  have hgb (x : E n) : |g x| ≤ M * B₀ := Direct.directApply_pointwise_bound ν _ hk
    (fun x => (hrows x).1) hB₀ (fun x => (hrows x).2) f hf hM hfb x
  have hq := quadratic_of_square_bound ν f g hf hg hfb hgb hH (h f hf ⟨M, hfb⟩)
  let σ (x : E n) : ℂ := (↑((w x : ℝ) * f x) : ℂ)
  have hwi : Integrable (fun x => (w x : ℝ)) := by
    refine ⟨hw.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    have ht := measure_lt_top ν univ
    rw [hν, withDensity_apply _ MeasurableSet.univ] at ht
    change (∫⁻ x, ‖(w x : ℝ)‖ₑ) < ⊤
    simpa [Real.eNorm_eq_ofReal] using ht
  have hσm : Measurable σ := Complex.continuous_ofReal.measurable.comp (hw.coe_nnreal_real.mul hf)
  have hσnorm (x : E n) : ‖σ x‖ = (w x : ℝ) * |f x| := by
    simp [σ, Complex.norm_real, Real.norm_eq_abs]
  have hσ₁ : Integrable σ := (hwi.const_mul M).mono' hσm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [hσnorm]
      exact (mul_le_mul_of_nonneg_left (hfb x) (NNReal.coe_nonneg _)).trans_eq (mul_comm _ _))
  have hσb (x : E n) : ‖σ x‖ ≤ B * M := by
    rw [hσnorm]
    exact mul_le_mul (hwb x) (hfb x) (abs_nonneg _) hB
  have hσ₂ : MemLp σ 2 := by
    apply (memLp_two_iff_integrable_sq_norm hσ₁.aestronglyMeasurable).mpr
    apply (hσ₁.norm.const_mul (B*M)).mono' (hσ₁.aestronglyMeasurable.norm.pow 2)
    exact Filter.Eventually.of_forall fun x => by
      change ‖‖σ x‖ ^ 2‖ ≤ (B*M)*‖σ x‖
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
      exact mul_le_mul_of_nonneg_right (hσb x) (norm_nonneg _)
  have henergy := Bessel.weighted_pairKernel_energy (by omega) i w hw f hσ₁ hσ₂
    (fun x => by simpa [σ, Complex.norm_real, Real.norm_eq_abs] using hσb x)
  rw [← hν] at henergy
  change (∫ x : E n, f x * g x ∂ν) =
    ∫ ξ : E n, symbol i ξ * ‖𝓕 σ ξ‖^2 at henergy
  have hdual := directional_pairing_le_spectral_energy i u hσ₁ hσ₂
  change ‖∫ x : E n, ⟪σ x, (f x : ℂ)⟫‖^2 ≤ _ at hdual
  have hpair : (∫ x : E n, ⟪σ x, (f x : ℂ)⟫) = (↑(∫ x, (f x)^2 ∂ν) : ℂ) := by
    rw [hν, integral_withDensity_eq_integral_smul hw, ← integral_complex_ofReal]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change ⟪σ x, (f x : ℂ)⟫ = (↑((w x : ℝ) * (f x)^2) : ℂ)
      simp [σ, RCLike.inner_apply, Complex.ofReal_mul, pow_two, mul_assoc, mul_comm, mul_left_comm]
  have hf₂ : 0 ≤ ∫ x, (f x)^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  rw [hpair, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf₂, ← henergy] at hdual
  have hb := hdual.trans (mul_le_mul_of_nonneg_right hq ENNReal.toReal_nonneg)
  change (∫ x, (f x)^2 ∂ν)^2 ≤
    (H * ∫ x, (f x)^2 ∂ν) * (energy u).toReal at hb
  by_cases hzero : ∫ x, (f x)^2 ∂ν = 0
  · change (∫ x, (f x)^2 ∂ν) ≤ _
    rw [hzero]
    positivity
  apply (mul_le_mul_iff_of_pos_right (lt_of_le_of_ne hf₂ (Ne.symm hzero))).mp
  simpa only [pow_two, mul_right_comm H] using hb

/-- Local density-independent strong estimate for translates of one fixed compact template. -/
theorem strong_of_capacity_bounded_supported {n : ℕ} (hn : 2 < n) (i : Fin n)
    {K : Set (E n)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : E n → ℝ) (A : ℝ≥0∞) (z : E n),
      Measurable a → HasCompactSupport a → (∀ y, y-z ∉ K → a y = 0) →
      (∃ B : ℝ, ∀ y, (a y)^2 ≤ B) →
      A ≠ 0 → A ≠ ⊤ → capacityBound i a A →
      strongBound i a (ENNReal.ofReal C * A) := by
  obtain ⟨c, hc, hg⟩ := capacity_ball_growth_of_supported (by omega : 2 ≤ n) i hK
  obtain ⟨C, hC, htest⟩ := Bessel.weighted_pairKernel_testing n hn
  let P := C * (4 + c * Bessel.pairKernelConstant n)
  have hP : 0 < P := mul_pos hC
    (add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hc (Bessel.pairKernelConstant_nonneg hn)))
  refine ⟨P, hP, ?_⟩
  intro a A z ha hsa hsupport ⟨B, hbound⟩ hA0 hA hcap
  let w (x : E n) : ℝ≥0 := ((a x)^2).toNNReal
  have hw : Measurable w := (ha.pow_const (2 : ℕ)).real_toNNReal
  have hwa (x : E n) : (w x : ℝ) = (a x)^2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hb (x : E n) : (w x : ℝ) ≤ B := by rw [hwa]; exact hbound _
  have hB : 0 ≤ B := (sq_nonneg (a 0)).trans (hbound 0)
  have hws : HasCompactSupport w := hsa.comp_left (g := fun t : ℝ => (t^2).toNNReal) (by simp)
  let ν : Measure (E n) := volume.withDensity (fun x => ↑(w x))
  have hwi : Integrable (fun x => (w x : ℝ)) := by
    apply memLp_one_iff_integrable.mp
    apply (hws.comp_left NNReal.coe_zero).memLp_of_bound
      hw.coe_nnreal_real.aestronglyMeasurable B
    exact Filter.Eventually.of_forall fun x => by simpa using hb x
  have hνf : ν univ < ⊤ := by
    change (volume.withDensity fun x => ↑(w x)) univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hi := hwi.hasFiniteIntegral
    change (∫⁻ x, ‖(w x : ℝ)‖ₑ) < ⊤ at hi
    simpa [Real.eNorm_eq_ofReal] using hi
  letI : IsFiniteMeasure ν := ⟨hνf⟩
  have hν : ν = volume.withDensity (fun x => ENNReal.ofReal ((a x)^2)) := rfl
  have hgrowth (x : E n) (r : ℝ) (hr : 0 < r) :
      ν.real (Metric.ball x r) ≤ (c * A.toReal) * r^(n-2) := by
    have hrhs : A * ENNReal.ofReal (c * r^(n-2)) ≠ ⊤ := ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top
    have hh := ENNReal.toReal_mono hrhs (hg a A z hcap hsupport x r hr)
    have he : ν (Metric.ball x r) = mass a (Metric.ball x r) :=
      withDensity_apply _ Metric.isOpen_ball.measurableSet
    rw [← he, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hh
    simpa [Measure.real, mul_assoc, mul_left_comm] using hh
  have hApos : 0 < A.toReal := ENNReal.toReal_pos hA0 hA
  have hdiag (S : Set (E n)) (hS : MeasurableSet S) :=
    weighted_diagonal_testing_of_capacity (by omega) i a w hw hwa hb hA hcap ν rfl hS
  have hop := htest i w ν (c*A.toReal) (4*A.toReal) B hw hws hb rfl hνf
    (by positivity) (by positivity) hB hgrowth hdiag
  have heq : C * (4*A.toReal + c*A.toReal*Bessel.pairKernelConstant n) = P*A.toReal := by
    dsimp [P]
    ring
  rw [heq] at hop
  intro u
  have hbnd := directional_strong_of_weighted_action hn i w hw hB hb ν rfl
    (mul_pos hP hApos) hop u
  have hcD : Continuous (D i u.1) := (derivativeTest u i).2.1.continuous
  have hsD : HasCompactSupport (D i u.1) := (derivativeTest u i).2.2
  have hi : Integrable (fun x => (D i u.1 x)^2) ν :=
    (hcD.pow 2).integrable_of_hasCompactSupport
      (by simpa [pow_two] using hsD.mul_left (f := D i u.1))
  have hmD : Measurable (fun x => ENNReal.ofReal ((D i u.1 x)^2)) :=
    (hcD.pow 2).measurable.ennreal_ofReal
  have hconv : (∫⁻ x, ENNReal.ofReal ((a x * D i u.1 x)^2)) =
      ENNReal.ofReal (∫ x, (D i u.1 x)^2 ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _),
      hν, lintegral_withDensity_eq_lintegral_mul _ (ha.pow_const (2 : ℕ)).ennreal_ofReal hmD]
    apply lintegral_congr
    intro x
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), Pi.mul_apply]
  change (∫⁻ x, ENNReal.ofReal ((a x * D i u.1 x)^2)) ≤ _
  rw [hconv]
  refine (ENNReal.ofReal_le_ofReal hbnd).trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hP.le hApos.le),
    ENNReal.ofReal_mul hP.le, ENNReal.ofReal_toReal hA, ENNReal.ofReal_toReal (energy_lt_top u).ne]

end Mazya60.DirectTarget
#print axioms Mazya60.DirectTarget.directional_strong_of_weighted_action

#print axioms Mazya60.DirectTarget.strong_of_capacity_bounded_supported
