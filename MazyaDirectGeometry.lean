import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic

/-! The modified centered maximal operator and its covering estimate (Section 3.1). -/

open Set Metric MeasureTheory TopologicalSpace
open scoped ENNReal

noncomputable section
namespace Mazya60.Direct

variable {X : Type*} [MetricSpace X] [SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Ball mass as a measurable function of the center. -/
theorem measurable_ball_mass (μ : Measure X) [SFinite μ] (r : ℝ) :
    Measurable (fun x => μ (ball x r)) := by
  have hs : MeasurableSet {p : X × X | dist p.2 p.1 < r} :=
    measurableSet_lt (continuous_snd.dist continuous_fst).measurable measurable_const
  exact measurable_measure_prodMk_left hs

/-- The numerator measure will be the measure with density `|h|` relative to `μ`. -/
def modifiedMaximal (μ κ : Measure X) (x : X) : ℝ≥0∞ :=
  ⨆ q : ℚ, κ (ball x (q : ℝ)) / μ (ball x (5 * (q : ℝ)))

theorem measurable_modifiedMaximal (μ κ : Measure X) [SFinite μ] [SFinite κ] :
    Measurable (modifiedMaximal μ κ) := by
  unfold modifiedMaximal
  exact Measurable.iSup fun q => (measurable_ball_mass κ _).div (measurable_ball_mass μ _)

/-- Rational radii recover the bound at every real radius by continuity from below. -/
theorem ball_ratio_le_modifiedMaximal (μ κ : Measure X) [IsFiniteMeasure μ]
    (hac : κ ≪ μ) (x : X) {r : ℝ} (hr : 0 < r) :
    κ (ball x r) / μ (ball x (5 * r)) ≤ modifiedMaximal μ κ x := by
  by_cases hz : μ (ball x (5 * r)) = 0
  · have hk : κ (ball x r) = 0 :=
      hac (measure_mono_null (ball_subset_ball (by linarith)) hz)
    simp [hk]
  apply (ENNReal.div_le_iff_le_mul (.inl hz) (.inl (measure_ne_top μ _))).2
  let B (q : {q : ℚ // (q : ℝ) < r}) := ball x (q.1 : ℝ)
  have hUnion : (⋃ q, B q) = ball x r := by
    ext y
    simp only [mem_iUnion, B, mem_ball]
    constructor
    · rintro ⟨q, hy⟩
      exact hy.trans q.2
    · intro hy
      obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hy
      exact ⟨⟨q, hqr⟩, hq⟩
  have hd : Directed (· ⊆ ·) B := by
    intro p q
    rcases le_total p.1 q.1 with hpq | hqp
    · exact ⟨q, ball_subset_ball (by exact_mod_cast hpq), Subset.rfl⟩
    · exact ⟨p, Subset.rfl, ball_subset_ball (by exact_mod_cast hqp)⟩
  rw [← hUnion, hd.measure_iUnion]
  apply iSup_le
  intro q
  by_cases hq : μ (ball x (5 * (q.1 : ℝ))) = 0
  · have hk : κ (B q) = 0 := by
      by_cases hpos : 0 < (q.1 : ℝ)
      · exact hac (measure_mono_null (ball_subset_ball (by linarith)) hq)
      · simp [B, ball_eq_empty.2 (le_of_not_gt hpos)]
    simp [hk]
  have h := (ENNReal.div_le_iff_le_mul (.inl hq) (.inl (measure_ne_top μ _))).1
    (le_iSup (fun q : ℚ => κ (ball x (q : ℝ)) / μ (ball x (5 * (q : ℝ)))) q.1)
  exact h.trans (mul_le_mul_right (measure_mono (ball_subset_ball (by linarith [q.2]))) _)

/-- A bounded density gives the same pointwise bound for its maximal function. -/
theorem modifiedMaximal_le_of_le_smul (μ κ : Measure X) {c : ℝ≥0∞}
    (h : κ ≤ c • μ) (x : X) : modifiedMaximal μ κ x ≤ c := by
  unfold modifiedMaximal
  apply iSup_le
  intro q
  apply ENNReal.div_le_of_le_mul
  by_cases hq : 0 < (q : ℝ)
  · exact (h _).trans (mul_le_mul_right (measure_mono (ball_subset_ball (by linarith))) c)
  · simp [ball_eq_empty.2 (le_of_not_gt hq)]

theorem modifiedMaximal_add_le (μ κ₁ κ₂ : Measure X) (x : X) :
    modifiedMaximal μ (κ₁ + κ₂) x ≤
      modifiedMaximal μ κ₁ x + modifiedMaximal μ κ₂ x := by
  unfold modifiedMaximal
  apply iSup_le
  intro q
  rw [Measure.add_apply, ENNReal.add_div]
  exact add_le_add (le_iSup (fun q : ℚ => κ₁ (ball x (q : ℝ)) /
    μ (ball x (5 * (q : ℝ)))) q)
    (le_iSup (fun q : ℚ => κ₂ (ball x (q : ℝ)) /
      μ (ball x (5 * (q : ℝ)))) q)

/-- The estimate at bounded witnessing radii is a direct application of the five-ball covering. -/
private theorem measure_ball_witness_le (μ κ : Measure X)
    (r : X → ℝ) (S : Set X) (R : ℝ) (t : ℝ≥0∞)
    (ht : t ≠ 0) (htt : t ≠ ⊤)
    (hr : ∀ x ∈ S, 0 < r x ∧ r x ≤ R)
    (hw : ∀ x ∈ S, t * μ (ball x (5 * r x)) ≤ κ (ball x (r x))) :
    μ S ≤ κ univ / t := by
  obtain ⟨U, hUS, hd, hc⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball S id r R
      (fun x hx => (hr x hx).2) 5 (by norm_num)
  have hcount : U.Countable :=
    hd.countable_of_isOpen (fun _ _ => isOpen_ball)
      (fun x hx => ⟨x, mem_ball_self (hr x (hUS hx)).1⟩)
  let _ : Countable U := hcount.to_subtype
  have hcover : S ⊆ ⋃ x : U, ball (x : X) (5 * r x) := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hc x hx
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hyx (mem_ball_self (hr x hx).1)⟩
  apply (ENNReal.le_div_iff_mul_le (.inl ht) (.inl htt)).2
  calc
    μ S * t ≤ (∑' x : U, μ (ball (x : X) (5 * r x))) * t :=
      mul_le_mul_left ((measure_mono hcover).trans (measure_iUnion_le _)) _
    _ ≤ ∑' x : U, κ (ball (x : X) (r x)) := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum fun x => by simpa only [mul_comm] using hw x (hUS x.2)
    _ = κ (⋃ x : U, ball (x : X) (r x)) := by
      symm
      exact measure_iUnion (hd.subtype _ _) (fun _ => measurableSet_ball)
    _ ≤ κ univ := measure_mono (subset_univ _)

/-- Weak type `(1,1)` for the modified maximal operator, in measure form. -/
theorem modifiedMaximal_weak_one (μ κ : Measure X) [IsFiniteMeasure μ]
    (hac : κ ≪ μ) {t : ℝ≥0∞} (ht : t ≠ 0) (htt : t ≠ ⊤) :
    μ {x | t < modifiedMaximal μ κ x} ≤ κ univ / t := by
  classical
  let S (n : ℕ) : Set X := {x | ∃ q : ℚ, (q : ℝ) ≤ n ∧
    t < κ (ball x (q : ℝ)) / μ (ball x (5 * (q : ℝ)))}
  have hS : Monotone S := fun i j hij x ⟨q, hq, hw⟩ =>
    ⟨q, hq.trans (by exact_mod_cast hij), hw⟩
  have hUnion : {x | t < modifiedMaximal μ κ x} = ⋃ n, S n := by
    ext x
    simp only [modifiedMaximal, mem_ofPred_eq, lt_iSup_iff, mem_iUnion, S]
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (q : ℝ)
      exact ⟨n, q, hn.le, hq⟩
    · rintro ⟨n, q, _, hq⟩
      exact ⟨q, hq⟩
  rw [hUnion, hS.measure_iUnion]
  apply iSup_le
  intro n
  have hx (x : S n) := x.2
  choose q hq hw using hx
  let r (x : X) : ℝ := if h : x ∈ S n then (q ⟨x, h⟩ : ℝ) else 0
  refine measure_ball_witness_le μ κ r (S n) n t ht htt ?_ ?_
  · intro x hx
    simp only [r, dite_eq_left hx]
    refine ⟨lt_of_not_ge fun hn => ?_, hq ⟨x, hx⟩⟩
    have hh := hw ⟨x, hx⟩
    rw [ball_eq_empty.2 hn, measure_empty, ENNReal.zero_div] at hh
    exact not_lt_zero hh
  · intro x hx
    simp only [r, dite_eq_left hx]
    have hh := hw ⟨x, hx⟩
    have hqpos : 0 < (q ⟨x, hx⟩ : ℝ) := lt_of_not_ge fun hn => by
      rw [ball_eq_empty.2 hn, measure_empty, ENNReal.zero_div] at hh
      exact not_lt_zero hh
    have hm : μ (ball x (5 * (q ⟨x, hx⟩ : ℝ))) ≠ 0 := fun hz => by
      have hzero : κ (ball x (q ⟨x, hx⟩ : ℝ)) = 0 :=
        hac (measure_mono_null (ball_subset_ball (by linarith)) hz)
      rw [hzero, ENNReal.zero_div] at hh
      exact not_lt_zero hh
    exact ((ENNReal.lt_div_iff_mul_lt (.inl hm)
      (.inl (measure_ne_top μ _))).1 hh).le

/-- The low part contributes at most the threshold pointwise. The weak
estimate for the high part bounds the full distribution at twice that threshold. -/
theorem modifiedMaximal_high_part (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ≥0∞) (hf : Measurable f) {a : ℝ≥0∞}
    (ha : a ≠ 0) (hat : a ≠ ⊤) :
    μ {x | a + a < modifiedMaximal μ (μ.withDensity f) x} ≤
      (∫⁻ x in {x | a < f x}, f x ∂μ) / a := by
  let S := {x | a < f x}
  let lo := Sᶜ.indicator f
  let hi := S.indicator f
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf
  have hlo : Measurable lo := hf.indicator hS.compl
  have hsum : lo + hi = f := by
    funext x
    by_cases hx : x ∈ S <;> simp [lo, hi, hx]
  have hlo_bound : μ.withDensity lo ≤ a • μ := by
    rw [← withDensity_const]
    apply withDensity_mono
    exact Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ S
      · simp [lo, hx]
      · simpa [lo, hx] using le_of_not_gt hx
  have hd : μ.withDensity f = μ.withDensity lo + μ.withDensity hi := by
    rw [← withDensity_add_left hlo, hsum]
  have hsub : {x | a + a < modifiedMaximal μ (μ.withDensity f) x} ⊆
      {x | a < modifiedMaximal μ (μ.withDensity hi) x} := by
    intro x hx
    change a < modifiedMaximal μ (μ.withDensity hi) x
    by_contra! hn
    have hle : modifiedMaximal μ (μ.withDensity f) x ≤ a + a := by
      rw [hd]
      exact (modifiedMaximal_add_le _ _ _ _).trans
        (add_le_add (modifiedMaximal_le_of_le_smul _ _ hlo_bound _) hn)
    exact (not_lt_of_ge hle) hx
  apply (measure_mono hsub).trans
  have h := modifiedMaximal_weak_one μ (μ.withDensity hi)
    (withDensity_absolutelyContinuous μ hi) ha hat
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    hi, lintegral_indicator hS] using h

end Mazya60.Direct
#print axioms Mazya60.Direct.measurable_modifiedMaximal
#print axioms Mazya60.Direct.modifiedMaximal_weak_one
#print axioms Mazya60.Direct.ball_ratio_le_modifiedMaximal
#print axioms Mazya60.Direct.modifiedMaximal_le_of_le_smul
#print axioms Mazya60.Direct.modifiedMaximal_add_le
#print axioms Mazya60.Direct.modifiedMaximal_high_part
