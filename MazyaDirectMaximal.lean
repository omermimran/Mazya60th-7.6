import Mathlib
import MazyaDirectGeometry
import MazyaDirectRestricted
import MazyaLayerCake

/-! Version 2, section 3.1. The restricted absolute integral and weak-L²
bounds control the high part. The covering estimate and low/high split from
`MazyaDirectGeometry` then give weak type (2,2) for the maximal function. -/
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Mazya60.Direct

variable {X : Type*} [MeasurableSpace X]

/-- The high part of a function has small L1 integral, using only the
restricted absolute integral estimate and its weak-L2 consequence. -/
theorem high_part_integral (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (habs : (∫ x in {x | a ≤ |f x|}, |f x| ∂μ) ≤
      A * Real.sqrt (μ.real {x | a ≤ |f x|}))
    (hweak : μ.real {x | a ≤ |f x|} ≤ A^2/a^2) :
    (∫ x in {x | a ≤ |f x|}, |f x| ∂μ) ≤ A^2/a := by
  have h := Real.sqrt_le_sqrt hweak
  have hs : Real.sqrt (A^2/a^2) = A/a := by
    rw [← div_pow, Real.sqrt_sq (div_nonneg hA ha.le)]
  rw [hs] at h
  calc
    _ ≤ A * Real.sqrt (μ.real {x | a ≤ |f x|}) := habs
    _ ≤ A * (A/a) := mul_le_mul_of_nonneg_left h hA
    _ = A^2/a := by ring

/-- Maximal weak-L2 transfer, with M(h)=M(h_low+h_high) ≤ M(h_low)+M(h_high)
encoded by the explicit pointwise split. The high part is the nonnegative
function |h| times the indicator of |h| ≥ t/2. -/
theorem maximal_tail_of_split (μ : Measure X) [IsFiniteMeasure μ]
    (Mh Mhigh : X → ℝ) {A t : ℝ} (ht : 0 < t)
    (hsplit : ∀ x, Mh x ≤ t/2 + Mhigh x)
    (hweak : μ.real {x | t/2 ≤ Mhigh x} ≤ (A^2/(t/2))/(t/2)) :
    μ.real {x | t ≤ Mh x} ≤ 4*A^2/t^2 := by
  have hs : {x | t ≤ Mh x} ⊆ {x | t/2 ≤ Mhigh x} := by
    intro x hx
    change t ≤ Mh x at hx
    change t/2 ≤ Mhigh x
    linarith [hsplit x]
  calc
    μ.real {x | t ≤ Mh x} ≤ μ.real {x | t/2 ≤ Mhigh x} :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hs)
    _ ≤ (A^2/(t/2))/(t/2) := hweak
    _ = 4*A^2/t^2 := by field_simp [ne_of_gt ht] <;> ring

/-- Apply the concrete maximal operator to a real function with the
restricted absolute integral and weak bounds supplied by indicator testing. -/
theorem modifiedMaximal_weak_two_of_restricted
    [MetricSpace X] [TopologicalSpace.SeparableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (hfi : Integrable f μ)
    {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (habs : (∫ x in {x | a ≤ |f x|}, |f x| ∂μ) ≤
      A * Real.sqrt (μ.real {x | a ≤ |f x|}))
    (hweak : μ.real {x | a ≤ |f x|} ≤ A^2/a^2) :
    μ {x | ENNReal.ofReal (2*a) <
      modifiedMaximal μ (μ.withDensity (fun x => ENNReal.ofReal |f x|)) x} ≤
      ENNReal.ofReal (A^2/a^2) := by
  have hs : {x | ENNReal.ofReal a < ENNReal.ofReal |f x|} = {x | a < |f x|} := by
    ext x
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.le
  have hh := modifiedMaximal_high_part μ (fun x => ENNReal.ofReal |f x|)
    hf.abs.ennreal_ofReal (ENNReal.ofReal_ne_zero_iff.mpr ha) ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_add ha.le ha.le, ← two_mul, hs,
    ← ofReal_integral_eq_lintegral_ofReal hfi.abs.integrableOn
      (Filter.Eventually.of_forall fun x => abs_nonneg (f x))] at hh
  refine hh.trans ?_
  rw [← ENNReal.ofReal_div_of_pos ha, pow_two a, ← div_div]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ ha.le
  refine le_trans (setIntegral_mono_set (s := {x | a < |f x|})
    (t := {x | a ≤ |f x|}) hfi.abs.integrableOn
    (Filter.Eventually.of_forall fun x => abs_nonneg (f x)) ?_) ?_
  · exact Filter.Eventually.of_forall fun x h => show a ≤ |f x| from le_of_lt h
  · exact high_part_integral μ f hA ha habs hweak

/-- Integrated maximal bound for a bounded function with restricted absolute testing. -/
theorem modifiedMaximal_restricted_L1
    [MetricSpace X] [TopologicalSpace.SeparableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : Measurable f)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hb : ∀ x, |f x| ≤ B)
    (htest : ∀ F : Set X, MeasurableSet F →
      (∫ x in F, |f x| ∂μ) ≤ A * Real.sqrt (μ.real F))
    (E : Set X) (hE : MeasurableSet E) :
    (∫ x in E, (modifiedMaximal μ
      (μ.withDensity (fun y => ENNReal.ofReal |f y|)) x).toReal ∂μ) ≤
        8 * A * Real.sqrt (μ.real E) := by
  let κ := μ.withDensity (fun y => ENNReal.ofReal |f y|)
  let M := modifiedMaximal μ κ
  have hκ : κ ≤ ENNReal.ofReal B • μ := by
    rw [← withDensity_const]
    exact withDensity_mono (Filter.Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (hb x))
  have hκfin : κ univ < ⊤ :=
    (hκ univ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top (measure_lt_top μ _))
  let _ : IsFiniteMeasure κ := ⟨hκfin⟩
  have hM (x : X) : M x ≤ ENNReal.ofReal B := modifiedMaximal_le_of_le_smul μ κ hκ x
  have hMt (x : X) : M x ≠ ⊤ := ne_of_lt ((hM x).trans_lt ENNReal.ofReal_ne_top.lt_top)
  have hMi : Integrable (fun x => (M x).toReal) (μ.restrict E) :=
    (integrable_const B).mono' (measurable_modifiedMaximal μ κ).ennreal_toReal.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_ofReal hB]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM x))
  have hfi : Integrable f μ := (integrable_const B).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  have htail (s : ℝ) (hs : 0 < s) :
      (μ.restrict E).real {x | s ≤ (M x).toReal} ≤ (16 * A^2) / s^2 := by
    have hs' : 0 < s/4 := by positivity
    have hh := modifiedMaximal_weak_two_of_restricted μ f hf hfi hA hs'
      (htest _ (measurableSet_le measurable_const hf.abs))
      (weak_two_of_restricted_abs μ f hf hfi hA htest hs')
    have hsub : {x | s ≤ (M x).toReal} ⊆ {x | ENNReal.ofReal (2*(s/4)) < M x} := by
      intro x hx
      have hlt : 2*(s/4) < (M x).toReal := lt_of_lt_of_le (by linarith) hx
      change ENNReal.ofReal (2*(s/4)) < M x
      rw [← ENNReal.ofReal_toReal (hMt x)]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.2 hlt
    have hmeasure := ((Measure.restrict_le_self : μ.restrict E ≤ μ) _).trans
      ((measure_mono hsub).trans hh)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    calc
      _ ≤ A^2/(s/4)^2 := hreal
      _ = _ := by ring
  have hh := Mazya60.LayerCake.nonnegative_L1_bound (μ.restrict E)
    (fun x => (M x).toReal) hMi (fun _ => ENNReal.toReal_nonneg)
    (show 0 ≤ 16*A^2 by positivity) htail
  rw [show (μ.restrict E).real univ = μ.real E by
    simp [measureReal_def, Measure.restrict_apply, hE]] at hh
  rw [mul_assoc, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16),
    Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA, show Real.sqrt 16 = 4 by
      rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]] at hh
  exact hh.trans_eq (by ring)

end Mazya60.Direct
#print axioms Mazya60.Direct.high_part_integral
#print axioms Mazya60.Direct.maximal_tail_of_split
#print axioms Mazya60.Direct.modifiedMaximal_weak_two_of_restricted
#print axioms Mazya60.Direct.modifiedMaximal_restricted_L1
