import Mathlib
import MazyaTail
import MazyaDirectCotlar
import MazyaDirectAllocation

/-! Version 2, section 3.3: the distribution argument for the atomic step.
The exceptional-set assembly accepts the integral error and signed testing
bounds as hypotheses. The single-cell estimates below derive the cancellation
and annular errors directly from kernel control and growth. -/
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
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

/-- The far-only test at a point in a cell differs from the truncation
centered at that point by an integrable intervening annulus. -/
theorem atomic_cell_test_pointwise [MetricSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ) (c y : X) (F : Set X) (hF : MeasurableSet F)
    (d : ℕ) {r C G : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hy : y ∈ Metric.ball c r) (hi : Integrable (K y) μ)
    (hgrowth : ∀ s > 0, μ.real (Metric.ball y s) ≤ G * s^d)
    (hsize : ∀ z ≠ y, |K y z| ≤ C / (dist z y)^d) :
    |indicatorIntegral μ K (F \ Metric.ball c (2*r)) y| ≤
      |truncatedIndicator μ K F r y| + C * G * (3 : ℝ)^d := by
  let S := F \ Metric.ball y r
  let U := F \ Metric.ball c (2*r)
  have hy' : dist y c < r := hy
  have hinner : Metric.ball y r ⊆ Metric.ball c (2*r) := by
    intro z hz
    have hz' : dist z y < r := hz
    change dist z c < 2*r
    linarith [dist_triangle z y c, hy', hz']
  have houter : Metric.ball c (2*r) ⊆ Metric.ball y (3*r) := by
    intro z hz
    have hz' : dist z c < 2*r := hz
    have ht := dist_triangle z c y
    rw [dist_comm c y] at ht
    change dist z y < 3*r
    linarith [ht, hy', hz']
  have hUS : U ⊆ S := sdiff_subset_sdiff_right hinner
  have hD : S \ U ⊆ Metric.ball y (3*r) := by
    intro z hz
    apply houter
    by_contra h
    exact hz.2 ⟨hz.1.1, h⟩
  have hmass : μ.real (S \ U) ≤ G * (3*r)^d :=
    (ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono hD)).trans (hgrowth _ (by positivity))
  have hnorm := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := S \ U)
    (f := K y) (C := C / r^d) (measure_lt_top μ _) (by
      intro z hz
      have hd : r ≤ dist z y := le_of_not_gt hz.1.2
      have hne : z ≠ y := by
        intro he
        rw [he, dist_self] at hd
        exact hr.not_ge hd
      rw [Real.norm_eq_abs]
      exact (hsize z hne).trans (div_le_div_of_nonneg_left hC
        (pow_pos hr _) (pow_le_pow_left₀ hr.le hd _)))
  rw [Real.norm_eq_abs, setIntegral_sdiff (hF.diff measurableSet_ball) hi.integrableOn hUS] at hnorm
  have herror : |(∫ z in S, K y z ∂μ) - ∫ z in U, K y z ∂μ| ≤ C * G * (3 : ℝ)^d := by
    refine hnorm.trans ((mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq ?_)
    rw [mul_pow]
    field_simp [hr.ne']
    <;> ring
  change |∫ z in U, K y z ∂μ| ≤ |∫ z in S, K y z ∂μ| + _
  calc
    _ = |(∫ z in S, K y z ∂μ) + ((∫ z in U, K y z ∂μ) - ∫ z in S, K y z ∂μ)| :=
      congrArg abs (by ring)
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (by rwa [abs_sub_comm]))

/-- Integrated signed test for the far-only contribution of a single cell. -/
theorem atomic_cell_signed_test [MetricSpace X] [SecondCountableTopology X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ) (hK : Measurable (Function.uncurry K))
    (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ x, Integrable (K x) μ)
    {B C G r : ℝ} (hB : 0 ≤ B) (hbound : ∀ x, (∫ y, |K x y| ∂μ) ≤ B)
    (hC : 0 ≤ C) (hr : 0 < r) (c : X) (d : ℕ)
    (hgrowth : ∀ x s, 0 < s → μ.real (Metric.ball x s) ≤ G * s^d)
    (hsize : ∀ x y, y ≠ x → |K x y| ≤ C / (dist y x)^d)
    (E F : Set X) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hsub : E ⊆ Metric.ball c r) :
    |∫ x in F \ Metric.ball c (2*r), indicatorIntegral μ K E x ∂μ| ≤
      (∫ x in E, (⨆ s : {s : ℝ // 0 < s},
        ENNReal.ofReal |truncatedIndicator μ K F s.val x|).toReal ∂μ) +
        (C * G * (3 : ℝ)^d) * μ.real E := by
  let U := F \ Metric.ball c (2*r)
  let T (x : X) := ⨆ s : {s : ℝ // 0 < s}, ENNReal.ofReal |truncatedIndicator μ K F s.val x|
  let D : ℝ := C * G * (3 : ℝ)^d
  have hb (x : X) (S : Set X) : |indicatorIntegral μ K S x| ≤ B :=
    abs_integral_le_integral_abs.trans ((setIntegral_le_integral (hrow x).abs
      (Eventually.of_forall fun y => abs_nonneg (K x y))).trans (hbound x))
  have hT (x : X) : T x ≤ ENNReal.ofReal B :=
    iSup_le fun s => ENNReal.ofReal_le_ofReal (hb x (F \ Metric.ball x s.val))
  have hTi : Integrable (fun x => (T x).toReal) μ :=
    (integrable_const B).mono'
      (measurable_indicator_maximalTruncation μ K hK hrow F hF).ennreal_toReal.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_ofReal hB]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hT x))
  have hUm : Measurable (indicatorIntegral μ K U) := by
    have he : truncatedIndicator μ K U 0 = indicatorIntegral μ K U := by
      funext x
      simp [truncatedIndicator, indicatorIntegral]
    exact he ▸ measurable_truncatedIndicator μ K hK U (hF.diff measurableSet_ball) 0
  have hUi : Integrable (indicatorIntegral μ K U) μ :=
    (integrable_const B).mono' hUm.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x U)
  have hm (x : X) (hx : x ∈ E) : |indicatorIntegral μ K U x| ≤ (T x).toReal + D := by
    have hh := atomic_cell_test_pointwise μ K c x F hF d hr hC (hsub hx) (hrow x)
      (hgrowth x) (hsize x)
    have hk : ENNReal.ofReal |truncatedIndicator μ K F r x| ≤ T x :=
      le_iSup (fun s : {s : ℝ // 0 < s} =>
        ENNReal.ofReal |truncatedIndicator μ K F s.val x|) ⟨r, hr⟩
    have ht := ENNReal.toReal_mono (ne_of_lt ((hT x).trans_lt ENNReal.ofReal_ne_top.lt_top)) hk
    rw [ENNReal.toReal_ofReal (abs_nonneg _)] at ht
    exact hh.trans (add_le_add ht le_rfl)
  rw [indicator_pair_swap μ K hK hrow hB hbound hsym U E]
  have hi := setIntegral_mono_on hUi.abs.integrableOn
    (hTi.add (integrable_const D)).integrableOn hE hm
  change _ ≤ ∫ x in E, (T x).toReal + D ∂μ at hi
  rw [integral_add hTi.integrableOn (integrable_const D), setIntegral_const, smul_eq_mul,
    mul_comm (μ.real E) D] at hi
  exact abs_integral_le_integral_abs.trans hi

/-- The full single-cell replacement error outside any set containing
the allocated ball. Both near and far portions are controlled. -/
theorem atomic_cell_error [MetricSpace X] [SecondCountableTopology X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K)) (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ x, Integrable (K x) μ) {B : ℝ}
    (hbound : ∀ x, (∫ y, |K x y| ∂μ) ≤ B)
    (c : X) (E Q : Set X) (hE : MeasurableSet E) (hQ : MeasurableSet Q) (d : ℕ)
    {a t r C G : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hr : 0 < r) (hC : 0 ≤ C)
    (hsub : E ⊆ Metric.ball c r) (hcover : Metric.ball c r ⊆ Q) (hm : μ.real E = a / t)
    (hgrowth : ∀ s > 0, μ.real (Metric.ball c s) ≤ G * s^d)
    (hsize : ∀ x y, x ≠ y → |K x y| ≤ C / (dist x y)^d)
    (hreg : ∀ x y, x ≠ c → dist c y ≤ dist x c / 2 →
      |K x c - K x y| ≤ C * dist c y / (dist x c)^(d+1)) :
    (∫ x in Qᶜ, |a * K x c - t *
      (Metric.ball c (2*r))ᶜ.indicator (indicatorIntegral μ K E) x| ∂μ) ≤
      2 * (a * C * G * (2 : ℝ)^d) := by
  let R := Metric.ball c (2*r)
  let V := Rᶜ.indicator (indicatorIntegral μ K E)
  let H (x : X) := |a * K x c - t * V x|
  have hc : Integrable (fun x => K x c) μ := by
    change Integrable (fun x => K x c) μ
    exact (hrow c).congr (Eventually.of_forall fun x => hsym c x)
  have hEm : Measurable (indicatorIntegral μ K E) := by
    have he : truncatedIndicator μ K E 0 = indicatorIntegral μ K E := by
      funext x
      simp [truncatedIndicator, indicatorIntegral]
    exact he ▸ measurable_truncatedIndicator μ K hK E hE 0
  have hEi : Integrable (indicatorIntegral μ K E) μ :=
    (integrable_const B).mono' hEm.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact abs_integral_le_integral_abs.trans ((setIntegral_le_integral (hrow x).abs
        (Eventually.of_forall fun y => abs_nonneg (K x y))).trans (hbound x)))
  have hVi : Integrable V μ := hEi.indicator measurableSet_ball.compl
  have hHi : Integrable H μ := ((hc.const_mul a).sub (hVi.const_mul t)).abs
  have hn : (∫ x in Qᶜ ∩ R, H x ∂μ) ≤ a * C * G * (2:ℝ)^d := by
    have he : (∫ x in Qᶜ ∩ R, H x ∂μ) = ∫ x in Qᶜ ∩ R, |a * K x c| ∂μ := by
      apply setIntegral_congr_fun (hQ.compl.inter measurableSet_ball)
      intro x hx
      have h : x ∉ Rᶜ := fun hxR => hxR hx.2
      simp [H, V, h]
    rw [he]
    have hs : Qᶜ ∩ R ⊆ R \ Metric.ball c r :=
      fun _ hx => ⟨hx.2, fun hh => hx.1 (hcover hh)⟩
    have hb := setIntegral_mono_set
      (s := Qᶜ ∩ R) (t := R \ Metric.ball c r) (hc.const_mul a).abs.integrableOn
      (Eventually.of_forall fun x => abs_nonneg (a*K x c))
      (Eventually.of_forall hs)
    exact hb.trans (atomic_intervening_annulus μ K c d ha hr hC hgrowth (fun x hx => hsize x c hx))
  have hf : (∫ x in Qᶜ \ R, H x ∂μ) ≤ a * C * G * (2:ℝ)^d := by
    let H' (x : X) := |a * K x c - t * indicatorIntegral μ K E x|
    have he : (∫ x in Qᶜ \ R, H x ∂μ) = ∫ x in Qᶜ \ R, H' x ∂μ := by
      apply setIntegral_congr_fun (hQ.compl.diff measurableSet_ball)
      intro x hx
      have h : x ∈ Rᶜ := hx.2
      simp [H, H', V, h]
    rw [he]
    have hs : Qᶜ \ R ⊆ Rᶜ := fun _ hx => hx.2
    have hb := setIntegral_mono_set (s := Qᶜ \ R) (t := Rᶜ)
      (((hc.const_mul a).sub (hEi.const_mul t)).abs.integrableOn)
      (Eventually.of_forall fun x => abs_nonneg (a*K x c - t*indicatorIntegral μ K E x))
      (Eventually.of_forall hs)
    exact hb.trans (atomic_replacement_tail μ K hK c E hE d ha ht hr hC hsub hm hgrowth hsize hreg)
  change (∫ x in Qᶜ, H x ∂μ) ≤ _
  rw [← integral_inter_add_sdiff measurableSet_ball hHi.integrableOn]
  linarith

/-- Weak type for a finite positive atomic potential. The argument uses
the integrated Cotlar bound, finite ball allocation, and cancellation. -/
theorem finite_atomic_weak_one [MetricSpace X] [SecondCountableTopology X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K)) (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ x, Integrable (K x) μ) (d : ℕ)
    {B C G D₀ D₁ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) (hbound : ∀ x, (∫ y, |K x y| ∂μ) ≤ B)
    (hsphere : ∀ x r, μ (Metric.sphere x r) = 0)
    (hgrowth : ∀ x s, 0 < s → μ.real (Metric.ball x s) ≤ G * s^d)
    (hsize : ∀ x y, y ≠ x → |K x y| ≤ C / (dist y x)^d)
    (hreg : ∀ x z y, y ≠ x → dist x z ≤ dist x y / 2 →
      |K x y - K z y| ≤ C * dist x z / (dist x y)^(d+1))
    (hCotlar : ∀ E F, MeasurableSet E → MeasurableSet F →
      (∫ x in E, (⨆ s : {s : ℝ // 0 < s},
        ENNReal.ofReal |truncatedIndicator μ K F s.val x|).toReal ∂μ) ≤
          D₀ * μ.real E + D₁ * Real.sqrt (μ.real E * μ.real F))
    (c : ℕ → X) (a : ℕ → ℝ) (n : ℕ) (ha : ∀ j < n, 0 < a j)
    {s : ℝ} (hs : 0 < s) :
    μ.real {x | s < |∑ j ∈ Finset.range n, a j * K x (c j)|} ≤
      (3 + 2*C*G*(2:ℝ)^d) * (2*(D₀ + D₁ + C*G*(3:ℝ)^d) + 2) *
        (∑ j ∈ Finset.range n, a j) / s := by
  let I := Finset.range n
  let m := ∑ j ∈ I, a j
  let D : ℝ := 2*C*G*(2:ℝ)^d
  let P : ℝ := D₀ + D₁ + C*G*(3:ℝ)^d
  let L := 2*P + 1
  let t := s/(L+1)
  let U (x : X) := ∑ j ∈ I, a j * K x (c j)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hLp : 0 < L+1 := by dsimp [L]; linarith
  have ht : 0 < t := div_pos hs hLp
  have hm : 0 ≤ m := Finset.sum_nonneg fun j hj => (ha j (Finset.mem_range.1 hj)).le
  have heq : (L+1)*t = s := by dsimp [t]; field_simp
  have hfinish : (3+D)*m/t =
      (3 + 2*C*G*(2:ℝ)^d) * (2*(D₀ + D₁ + C*G*(3:ℝ)^d) + 2) * m / s := by
    dsimp [t, L, P, D]
    rw [div_div_eq_mul_div]
    ring
  change μ.real {x | s < |U x|} ≤ _
  rw [← hfinish]
  by_cases hbig : μ.real univ ≤ m/t
  · refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _))).trans
      (hbig.trans ?_)
    rw [mul_div_assoc]
    exact le_mul_of_one_le_left (div_nonneg hm ht.le) (by linarith)
  obtain ⟨r, hr, htotal⟩ := exists_allocatedBalls μ hsphere c (fun j => a j / t) n
    (fun j hj => div_pos (ha j hj) ht) (by
      simp_rw [← Finset.sum_div]
      exact lt_of_not_ge hbig)
  let Q := allocatedBalls c r n
  let E (j : ℕ) := Metric.ball (c j) (r j) \ allocatedBalls c r j
  let R (j : ℕ) := Metric.ball (c j) (2*r j)
  let Vj (j : ℕ) := (R j)ᶜ.indicator (indicatorIntegral μ K (E j))
  let V (x : X) := ∑ j ∈ I, Vj j x
  have hQ : MeasurableSet Q := measurableSet_allocatedBalls c r n
  have hE (j : ℕ) : MeasurableSet (E j) :=
    measurableSet_ball.diff (measurableSet_allocatedBalls c r j)
  have hrp {j : ℕ} (hj : j ∈ I) : 0 < r j := (hr j (Finset.mem_range.1 hj)).1
  have hmass : μ.real Q = m/t := by simpa [Q, m, I, Finset.sum_div] using htotal
  have hcover {j : ℕ} (hj : j ∈ I) : Metric.ball (c j) (r j) ⊆ Q :=
    fun x hx => mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨Finset.mem_range.1 hj, hx⟩⟩
  have hUnion : (⋃ j ∈ I, E j) = Q := by
    simpa only [I, E, Q, Finset.mem_range] using iUnion_allocatedCells c r n
  have hdis : Set.PairwiseDisjoint (↑I) E :=
    fun i _ j _ hij => allocatedCells_pairwise c r hij
  have hsumMass : (∑ j ∈ I, μ.real (E j)) = μ.real Q := by
    calc
      _ = ∑ j ∈ I, a j / t := by
        apply Finset.sum_congr rfl
        exact fun j hj => (hr j (Finset.mem_range.1 hj)).2
      _ = _ := by rw [← Finset.sum_div, hmass]
  have hUm : Measurable U := Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (hK.comp (measurable_id.prodMk measurable_const))
  have hcol (j : ℕ) : Integrable (fun x => a j * K x (c j)) μ :=
    ((hrow (c j)).const_mul (a j)).congr
      (Eventually.of_forall fun x => congrArg (a j * ·) (hsym (c j) x))
  have hUi : Integrable U μ := integrable_finsetSum I fun j _ => hcol j
  have hIm (j : ℕ) : Measurable (indicatorIntegral μ K (E j)) := by
    have he : truncatedIndicator μ K (E j) 0 = indicatorIntegral μ K (E j) := by
      funext x
      simp [truncatedIndicator, indicatorIntegral]
    exact he ▸ measurable_truncatedIndicator μ K hK _ (hE j) 0
  have hVm : Measurable V := Finset.measurable_sum _ fun j _ =>
    (hIm j).indicator measurableSet_ball.compl
  have hVi (j : ℕ) : Integrable (Vj j) μ := by
    apply Integrable.indicator _ measurableSet_ball.compl
    refine (integrable_const B).mono' (hIm j).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_integral_le_integral_abs.trans ((setIntegral_le_integral (hrow x).abs
      (Eventually.of_forall fun y => abs_nonneg (K x y))).trans (hbound x))
  have hVint : Integrable V μ := integrable_finsetSum I fun j _ => hVi j
  have herr : (∫ x in Qᶜ, |U x - t*V x| ∂μ) ≤ D*m := by
    let W (j : ℕ) (x : X) := a j * K x (c j) - t*Vj j x
    have hWi (j : ℕ) : Integrable (W j) μ := (hcol j).sub ((hVi j).const_mul t)
    have he (x : X) : U x - t*V x = ∑ j ∈ I, W j x := by
      simp [U, V, W, Finset.sum_sub_distrib, Finset.mul_sum]
    calc
      _ ≤ ∫ x in Qᶜ, ∑ j ∈ I, |W j x| ∂μ := by
        refine integral_mono ((hUi.sub (hVint.const_mul t)).abs.integrableOn)
          (integrable_finsetSum I fun j _ => (hWi j).abs.integrableOn) fun x => ?_
        rw [he]
        exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ I, ∫ x in Qᶜ, |W j x| ∂μ :=
        integral_finsetSum I (fun j _ => (hWi j).abs.integrableOn)
      _ ≤ ∑ j ∈ I, D * a j := by
        apply Finset.sum_le_sum
        intro j hj
        have h := atomic_cell_error μ K hK hsym hrow hbound (c j) (E j) Q (hE j) hQ d
          (ha j (Finset.mem_range.1 hj)).le ht (hrp hj) hC sdiff_subset (hcover hj)
          (hr j (Finset.mem_range.1 hj)).2 (hgrowth (c j))
          (fun x y hxy => by rw [dist_comm x y]; exact hsize x y hxy.symm)
          (fun x y hx hy => by
            rw [hsym x (c j), hsym x y, dist_comm x (c j)]
            exact hreg (c j) y x hx (by simpa only [dist_comm (c j) x] using hy))
        exact h.trans_eq (by dsimp [D]; ring)
      _ = _ := by rw [Finset.mul_sum]
  have hp (F : Set X) (hF : MeasurableSet F) :
      |∫ x in F, V x ∂μ| ≤ P*(μ.real Q + Real.sqrt (μ.real Q * μ.real F)) := by
    let T (x : X) := (⨆ u : {u : ℝ // 0 < u},
      ENNReal.ofReal |truncatedIndicator μ K F u.val x|).toReal
    have hTB (x : X) : (⨆ u : {u : ℝ // 0 < u},
        ENNReal.ofReal |truncatedIndicator μ K F u.val x|) ≤ ENNReal.ofReal B := by
      apply iSup_le
      intro u
      apply ENNReal.ofReal_le_ofReal
      exact abs_integral_le_integral_abs.trans ((setIntegral_le_integral (hrow x).abs
        (Eventually.of_forall fun y => abs_nonneg (K x y))).trans (hbound x))
    have hTi : Integrable T μ :=
      (integrable_const B).mono'
        (measurable_indicator_maximalTruncation μ K hK hrow F hF).ennreal_toReal.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_ofReal hB]
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hTB x))
    have hsumT : (∑ j ∈ I, ∫ x in E j, T x ∂μ) = ∫ x in Q, T x ∂μ := by
      rw [← hUnion]
      exact (integral_biUnion_finset I (fun j _ => hE j) hdis
        (fun j _ => hTi.integrableOn)).symm
    calc
      _ = |∑ j ∈ I, ∫ x in F, Vj j x ∂μ| := by
        rw [show (∫ x in F, V x ∂μ) = _ from
          integral_finsetSum I (fun j _ => (hVi j).integrableOn)]
      _ ≤ ∑ j ∈ I, |∫ x in F, Vj j x ∂μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ I, ((∫ x in E j, T x ∂μ) + (C*G*(3:ℝ)^d) * μ.real (E j)) := by
        apply Finset.sum_le_sum
        intro j hj
        unfold Vj
        rw [setIntegral_indicator measurableSet_ball.compl, ← Set.sdiff_eq]
        exact atomic_cell_signed_test μ K hK hsym hrow hB hbound hC (hrp hj)
          (c j) d hgrowth hsize (E j) F (hE j) hF sdiff_subset
      _ = (∫ x in Q, T x ∂μ) + (C*G*(3:ℝ)^d) * μ.real Q := by
        rw [Finset.sum_add_distrib, hsumT, ← Finset.mul_sum, hsumMass]
      _ ≤ _ := by
        have hh := hCotlar Q F hQ hF
        change (∫ x in Q, T x ∂μ) ≤ _ at hh
        have hQ₀ : 0 ≤ μ.real Q := ENNReal.toReal_nonneg
        have hCG : 0 ≤ C*G*(3:ℝ)^d := by positivity
        dsimp only [P]
        nlinarith [mul_nonneg hQ₀ hD₁,
          mul_nonneg hD₀ (Real.sqrt_nonneg (μ.real Q * μ.real F)),
          mul_nonneg hCG (Real.sqrt_nonneg (μ.real Q * μ.real F))]
  rw [← heq]
  exact atomic_tail_at_multiple μ U V hUm hVm hUi hVint Q hQ hm ht hP hD
    (by dsimp [L]; linarith) hmass herr hp

end Mazya60.Direct
#print axioms Mazya60.Direct.mass_of_large_average
#print axioms Mazya60.Direct.real_mass_union_le
#print axioms Mazya60.Direct.restricted_chebyshev
#print axioms Mazya60.Direct.auxiliary_tail
#print axioms Mazya60.Direct.atomic_tail_at_multiple
#print axioms Mazya60.Direct.atomic_replacement_pointwise
#print axioms Mazya60.Direct.atomic_replacement_tail
#print axioms Mazya60.Direct.atomic_intervening_annulus
#print axioms Mazya60.Direct.atomic_cell_test_pointwise
#print axioms Mazya60.Direct.atomic_cell_signed_test
#print axioms Mazya60.Direct.atomic_cell_error
#print axioms Mazya60.Direct.finite_atomic_weak_one
