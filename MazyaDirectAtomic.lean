import Mathlib
import MazyaTail

/-! Version 2, section 3.3: the distribution argument for the atomic step.
The exceptional-set assembly accepts the integral error and signed testing
bounds as hypotheses. The single-cell estimates below derive the cancellation
and annular errors directly from kernel control and growth. -/
open Set MeasureTheory
noncomputable section
namespace Mazya60.Direct

variable {X : Type*} [MeasurableSpace X]

/-- The scalar contradiction for a large positive or negative level set. -/
theorem mass_of_large_average {e m C L : ℝ}
    (he : 0 ≤ e) (hm : 0 ≤ m) (hC : 0 ≤ C) (hL : 2*C < L)
    (hp : L*m ≤ C*(e + Real.sqrt (e*m))) : m ≤ e := by
  by_contra! h
  have hm' : 0 < m := lt_of_le_of_lt he h
  have hs : Real.sqrt (e*m) ≤ m := by
    have hsq : e*m ≤ m^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h.le) hm]
    calc
      Real.sqrt (e*m) ≤ Real.sqrt (m^2) := Real.sqrt_le_sqrt hsq
      _ = m := Real.sqrt_sq hm
  have hb : C*(e + Real.sqrt (e*m)) ≤ C*(2*m) := by
    apply mul_le_mul_of_nonneg_left _ hC
    linarith
  have hh := mul_lt_mul_of_pos_right hL hm'
  linarith

/-- A reusable real-mass union bound for finite measures. -/
theorem real_mass_union_le (μ : Measure X) [IsFiniteMeasure μ]
    (A B : Set X) : μ.real (A ∪ B) ≤ μ.real A + μ.real B := by
  change (μ (A ∪ B)).toReal ≤ (μ A).toReal + (μ B).toReal
  rw [← ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ B)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨measure_ne_top μ A, measure_ne_top μ B⟩) (measure_union_le A B)

/-- Set-integral Chebyshev, proved directly with a constant minorant. -/
theorem restricted_chebyshev (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hm : Measurable f) (hi : Integrable f μ)
    (A : Set X) (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t) :
    μ.real (A ∩ {x | t ≤ |f x|}) ≤ (∫ x in A, |f x| ∂μ) / t := by
  let B : Set X := A ∩ {x | t ≤ |f x|}
  have hB : MeasurableSet B := hA.inter (measurableSet_le measurable_const hm.abs)
  have hc : IntegrableOn (fun _ : X => t) B μ := integrable_const t
  have hfB : IntegrableOn (fun x => |f x|) B μ := hi.abs.integrableOn
  have hmono := setIntegral_mono_on hc hfB hB
    (fun x (hx : x ∈ B) => hx.2)
  have hminor : t * μ.real B ≤ ∫ x in B, |f x| ∂μ := by
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hmono
  have hmajor : (∫ x in B, |f x| ∂μ) ≤ ∫ x in A, |f x| ∂μ := by
    apply setIntegral_mono_set hi.abs.integrableOn
    · exact Filter.Eventually.of_forall (fun x => abs_nonneg (f x))
    · exact Filter.Eventually.of_forall (fun _ hx => hx.1)
  apply (le_div_iff₀ ht).2
  simpa only [mul_comm] using hminor.trans hmajor

/-- The testing bound on V implies a distribution estimate at a fixed level. -/
theorem auxiliary_tail (μ : Measure X) [IsFiniteMeasure μ]
    (V : X → ℝ) (hm : Measurable V) (hi : Integrable V μ)
    {e C L : ℝ} (he : 0 ≤ e) (hC : 0 ≤ C) (hL : 2*C < L)
    (hp : ∀ F : Set X, MeasurableSet F →
      |∫ x in F, V x ∂μ| ≤ C*(e + Real.sqrt (e * μ.real F))) :
    μ.real {x | L ≤ |V x|} ≤ 2*e := by
  let P : Set X := {x | L ≤ V x}
  let N : Set X := {x | L ≤ -V x}
  have hP : MeasurableSet P := measurableSet_le measurable_const hm
  have hN : MeasurableSet N := measurableSet_le measurable_const hm.neg
  have hcP : IntegrableOn (fun _ : X => L) P μ := integrable_const L
  have hcN : IntegrableOn (fun _ : X => L) N μ := integrable_const L
  have hiP : IntegrableOn V P μ := hi.integrableOn
  have hiN : IntegrableOn (fun x => -V x) N μ := hi.neg.integrableOn
  have hpos := setIntegral_mono_on hcP hiP hP (fun x (hx : x ∈ P) => hx)
  have hneg := setIntegral_mono_on hcN hiN hN (fun x (hx : x ∈ N) => hx)
  have hpos' : L * μ.real P ≤ ∫ x in P, V x ∂μ := by
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hpos
  have hneg' : L * μ.real N ≤ -(∫ x in N, V x ∂μ) := by
    simpa [setIntegral_const, smul_eq_mul, mul_comm, integral_neg] using hneg
  have hp' : μ.real P ≤ e := mass_of_large_average he ENNReal.toReal_nonneg hC hL
    (hpos'.trans ((le_abs_self _).trans (hp P hP)))
  have hn' : μ.real N ≤ e := mass_of_large_average he ENNReal.toReal_nonneg hC hL
    (hneg'.trans ((neg_le_abs _).trans (hp N hN)))
  have hsub : {x | L ≤ |V x|} ⊆ P ∪ N := by
    intro x hx
    by_cases h : 0 ≤ V x
    · exact Or.inl (by simpa [P, abs_of_nonneg h] using hx)
    · exact Or.inr (by simpa [N, abs_of_neg (lt_of_not_ge h)] using hx)
  calc
    μ.real {x | L ≤ |V x|} ≤ μ.real (P ∪ N) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
    _ ≤ μ.real P + μ.real N := real_mass_union_le μ P N
    _ ≤ 2*e := by linarith

/-- Distribution estimate at the end of the atomic argument. The two key
analytic inputs are the integral error on Eᶜ and the signed set testing of V.
The result is a genuine measure inequality, not an assumed weak-type theorem. -/
theorem atomic_tail_at_multiple (μ : Measure X) [IsFiniteMeasure μ]
    (U V : X → ℝ) (hUm : Measurable U) (hVm : Measurable V)
    (hUi : Integrable U μ) (hVi : Integrable V μ)
    (E : Set X) (hE : MeasurableSet E)
    {m t C D L : ℝ} (hm : 0 ≤ m) (ht : 0 < t)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 2*C < L)
    (halloc : μ.real E = m/t)
    (herr : (∫ x in Eᶜ, |U x - t*V x| ∂μ) ≤ D*m)
    (hp : ∀ F : Set X, MeasurableSet F →
      |∫ x in F, V x ∂μ| ≤ C*(μ.real E + Real.sqrt (μ.real E * μ.real F))) :
    μ.real {x | (L+1)*t < |U x|} ≤ (3+D)*m/t := by
  let A : Set X := Eᶜ ∩ {x | t ≤ |U x - t*V x|}
  let B : Set X := {x | L ≤ |V x|}
  have hdiffm : Measurable (fun x => U x - t*V x) := hUm.sub (measurable_const.mul hVm)
  have hdiffi : Integrable (fun x => U x - t*V x) μ := hUi.sub (hVi.const_mul t)
  have hA : μ.real A ≤ D*m/t :=
    (restricted_chebyshev μ _ hdiffm hdiffi Eᶜ hE.compl ht).trans
      (div_le_div_of_nonneg_right herr ht.le)
  have hB : μ.real B ≤ 2*μ.real E :=
    auxiliary_tail μ V hVm hVi ENNReal.toReal_nonneg hC hL hp
  have hsub : {x | (L+1)*t < |U x|} ⊆ E ∪ A ∪ B := by
    intro x hx
    by_contra hn
    have hnotE : x ∉ E := fun h => hn (Or.inl (Or.inl h))
    have hnotA : x ∉ A := fun h => hn (Or.inl (Or.inr h))
    have hnotB : x ∉ B := fun h => hn (Or.inr h)
    have h1 : |U x - t*V x| < t := by
      apply lt_of_not_ge
      intro h
      exact hnotA ⟨hnotE, h⟩
    have h2 : |V x| < L := lt_of_not_ge hnotB
    have he : U x = (U x - t*V x) + t*V x := by ring
    have htri : |U x| ≤ |U x - t*V x| + t*|V x| := by
      calc
        |U x| = |(U x - t*V x) + t*V x| := congrArg abs he
        _ ≤ |U x - t*V x| + |t*V x| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_of_pos ht]
    change (L+1)*t < |U x| at hx
    nlinarith [mul_lt_mul_of_pos_left h2 ht]
  calc
    μ.real {x | (L+1)*t < |U x|} ≤ μ.real (E ∪ A ∪ B) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
    _ ≤ μ.real (E ∪ A) + μ.real B := real_mass_union_le μ _ _
    _ ≤ μ.real E + μ.real A + μ.real B :=
      add_le_add (real_mass_union_le μ E A) le_rfl
    _ ≤ μ.real E + D*m/t + 2*μ.real E := by linarith
    _ = (3+D)*m/t := by rw [halloc]; ring

/-- Replacing an atom by an equal mass on a cell cancels the constant
kernel value at the center. This is the pointwise estimate outside twice the ball. -/
theorem atomic_replacement_pointwise [MetricSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ) (c x : X) (E : Set X) (d : ℕ)
    {a t r C : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (hsub : E ⊆ Metric.ball c r) (hm : μ.real E = a / t)
    (hfar : 2*r ≤ dist x c) (hi : IntegrableOn (K x) E μ)
    (hreg : ∀ y, dist c y ≤ dist x c / 2 →
      |K x c - K x y| ≤ C * dist c y / (dist x c)^(d+1)) :
    |a * K x c - t * (∫ y in E, K x y ∂μ)| ≤
      a * (C * r / (dist x c)^(d+1)) := by
  have hmass : t * μ.real E = a := by
    rw [hm]
    field_simp
  have heq :
      a * K x c - t * (∫ y in E, K x y ∂μ) =
        t * (∫ y in E, (K x c - K x y) ∂μ) := by
    rw [integral_sub (integrable_const _) hi, setIntegral_const, smul_eq_mul, mul_sub,
      ← mul_assoc, hmass]
  have hbound : ‖∫ y in E, (K x c - K x y) ∂μ‖ ≤
      (C * r / (dist x c)^(d+1)) * μ.real E := by
    apply norm_setIntegral_le_of_norm_le_const (measure_lt_top μ E)
    intro y hy
    have hy' : dist c y ≤ r := by
      rw [dist_comm]
      exact (hsub hy).le
    rw [Real.norm_eq_abs]
    exact (hreg y (by linarith)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy' hC) (by positivity))
  rw [heq, abs_mul, abs_of_pos ht, ← Real.norm_eq_abs]
  calc
    _ ≤ t * ((C * r / (dist x c)^(d+1)) * μ.real E) :=
      mul_le_mul_of_nonneg_left hbound ht.le
    _ = _ := by
      rw [← hmass]
      ring

/-- The absolute cancellation error of one mass-matched atom and cell,
integrated on the exterior of twice its ball. -/
theorem atomic_replacement_tail [MetricSpace X] [SecondCountableTopology X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K)) (c : X) (E : Set X) (hE : MeasurableSet E) (d : ℕ)
    {a t r C G : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hr : 0 < r) (hC : 0 ≤ C)
    (hsub : E ⊆ Metric.ball c r) (hm : μ.real E = a / t)
    (hgrowth : ∀ s > 0, μ.real (Metric.ball c s) ≤ G * s^d)
    (hsize : ∀ x y, x ≠ y → |K x y| ≤ C / (dist x y)^d)
    (hreg : ∀ x y, x ≠ c → dist c y ≤ dist x c / 2 →
      |K x c - K x y| ≤ C * dist c y / (dist x c)^(d+1)) :
    (∫ x in (Metric.ball c (2*r))ᶜ, |a * K x c - t * (∫ y in E, K x y ∂μ)| ∂μ)
      ≤ a * C * G * (2 : ℝ)^d := by
  let S := (Metric.ball c (2*r))ᶜ
  let F (x : X) := |a * K x c - t * (∫ y in E, K x y ∂μ)|
  have hpoint (x : X) (hx : x ∈ S) : F x ≤ a * (C * r / (dist x c)^(d+1)) := by
    have hfar : 2*r ≤ dist x c := le_of_not_gt hx
    have hxc : x ≠ c := by
      intro h
      subst x
      rw [dist_self] at hfar
      linarith
    have hi : IntegrableOn (K x) E μ := by
      refine (integrable_const (C / r^d)).mono'
        (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hE] with y hy
      have hy' : dist y c < r := hsub hy
      have hd : r ≤ dist x y := by linarith [dist_triangle x y c]
      have hxy : x ≠ y := by
        intro h
        rw [h, dist_self] at hd
        exact hr.not_ge hd
      rw [Real.norm_eq_abs]
      exact (hsize x y hxy).trans (div_le_div_of_nonneg_left hC
        (pow_pos hr _) (pow_le_pow_left₀ hr.le hd _))
    exact atomic_replacement_pointwise μ K c x E d ht hC hsub hm hfar hi (fun y => hreg x y hxc)
  have hFm : Measurable F :=
    (((hK.comp (measurable_id.prodMk measurable_const)).const_mul a).sub
      ((hK.stronglyMeasurable.integral_prod_right' (ν := μ.restrict E)).measurable.const_mul t)).abs
  have hr' : 0 < 2*r := by positivity
  have hFi : IntegrableOn F S μ := by
    refine (integrable_const (a * (C * r / (2*r)^(d+1)))).mono' hFm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hd : 2*r ≤ dist x c := le_of_not_gt hx
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact (hpoint x hx).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (mul_nonneg hC hr.le) (pow_pos hr' _)
        (pow_le_pow_left₀ hr'.le hd _)) ha)
  have hb := Mazya60.Tail.far_field_bound_of_growth μ c F d hr'
    (show 0 ≤ a*C/2 by positivity) hgrowth hFi (by
      intro x hx
      rw [abs_of_nonneg (abs_nonneg _)]
      convert hpoint x hx using 1
      ring)
  rw [abs_of_nonneg (integral_nonneg (fun x => abs_nonneg _))] at hb
  convert hb using 1
  ring

/-- In the intervening annulus the replacement term is truncated, so
only the atom contributes. Its absolute integral is bounded by ball growth. -/
theorem atomic_intervening_annulus [MetricSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ) (c : X) (d : ℕ) {a r C G : ℝ}
    (ha : 0 ≤ a) (hr : 0 < r) (hC : 0 ≤ C)
    (hgrowth : ∀ s > 0, μ.real (Metric.ball c s) ≤ G * s^d)
    (hsize : ∀ x ≠ c, |K x c| ≤ C / (dist x c)^d) :
    (∫ x in Metric.ball c (2*r) \ Metric.ball c r, |a * K x c| ∂μ)
      ≤ a * C * G * (2 : ℝ)^d := by
  let S := Metric.ball c (2*r) \ Metric.ball c r
  have hmass : μ.real S ≤ G * (2*r)^d :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono sdiff_subset)).trans
      (hgrowth _ (by positivity))
  have hb : 0 ≤ a * (C / r^d) := by positivity
  have hInt : (∫ x in S, |a * K x c| ∂μ) ≤ (a * (C / r^d)) * μ.real S := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := S)
      (f := fun x => |a * K x c|) (C := a * (C / r^d)) (measure_lt_top μ S) (by
        intro x hx
        have hd : r ≤ dist x c := le_of_not_gt hx.2
        have hne : x ≠ c := by
          intro he
          rw [he, dist_self] at hd
          exact hr.not_ge hd
        rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg ha]
        exact mul_le_mul_of_nonneg_left ((hsize x hne).trans
          (div_le_div_of_nonneg_left hC (pow_pos hr _) (pow_le_pow_left₀ hr.le hd _))) ha)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun x => abs_nonneg _))] at h
    exact h
  calc
    _ ≤ (a * (C / r^d)) * μ.real S := hInt
    _ ≤ (a * (C / r^d)) * (G * (2*r)^d) := mul_le_mul_of_nonneg_left hmass hb
    _ = _ := by
      rw [mul_pow]
      field_simp [hr.ne']
      <;> ring

end Mazya60.Direct
#print axioms Mazya60.Direct.mass_of_large_average
#print axioms Mazya60.Direct.real_mass_union_le
#print axioms Mazya60.Direct.restricted_chebyshev
#print axioms Mazya60.Direct.auxiliary_tail
#print axioms Mazya60.Direct.atomic_tail_at_multiple
#print axioms Mazya60.Direct.atomic_replacement_pointwise
#print axioms Mazya60.Direct.atomic_replacement_tail
#print axioms Mazya60.Direct.atomic_intervening_annulus
