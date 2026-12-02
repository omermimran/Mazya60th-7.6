import Mathlib

/-! Version 2, section 3.1: restricted pair, absolute integral and weak-L2.
All measures here are finite.  The Hilbert vectors model S* applied to
indicators; their concrete identification is a separate obligation. -/
open Set MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Mazya60.Direct

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A positive Gram representation of the indicator pairing. -/
theorem gram_pair (μ : Measure X) (v : Set X → H)
    {J : ℝ} (hJ : 0 ≤ J)
    (ht : ∀ E, MeasurableSet E → ‖v E‖ ^ 2 ≤ J * μ.real E)
    {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    abs (@inner ℝ H _ (v E) (v F)) ≤ J * Real.sqrt (μ.real E) * Real.sqrt (μ.real F) := by
  have h1 : ‖v E‖ ≤ Real.sqrt (J * μ.real E) := Real.le_sqrt_of_sq_le (ht E hE)
  have h2 : ‖v F‖ ≤ Real.sqrt (J * μ.real F) := Real.le_sqrt_of_sq_le (ht F hF)
  calc
    abs (@inner ℝ H _ (v E) (v F)) ≤ ‖v E‖ * ‖v F‖ := abs_real_inner_le_norm _ _
    _ ≤ Real.sqrt (J * μ.real E) * Real.sqrt (J * μ.real F) :=
      mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hJ, Real.sqrt_mul hJ]
      calc
        (Real.sqrt J * Real.sqrt (μ.real E)) * (Real.sqrt J * Real.sqrt (μ.real F)) =
          (Real.sqrt J * Real.sqrt J) * Real.sqrt (μ.real E) * Real.sqrt (μ.real F) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hJ]

/-- Sign splitting, for arbitrary F, not only F contained in E.
We use constant 2 instead of sqrt(2) in the manuscript. -/
theorem restricted_abs (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hm : Measurable f) (hi : Integrable f μ)
    {A : ℝ} (hA : 0 ≤ A)
    (hp : ∀ F : Set X, MeasurableSet F →
      |∫ x in F, f x ∂μ| ≤ A * Real.sqrt (μ.real F))
    (F : Set X) (hF : MeasurableSet F) :
    (∫ x in F, |f x| ∂μ) ≤ 2 * A * Real.sqrt (μ.real F) := by
  let P : Set X := {x | 0 ≤ f x}
  let N : Set X := {x | f x ≤ 0}
  have hP : MeasurableSet P := measurableSet_le measurable_const hm
  have hN : MeasurableSet N := measurableSet_le hm measurable_const
  have mono (S : Set X) (hS : S ⊆ F) :
      A * Real.sqrt (μ.real S) ≤ A * Real.sqrt (μ.real F) := by
    apply mul_le_mul_of_nonneg_left _ hA
    apply Real.sqrt_le_sqrt
    exact ENNReal.toReal_mono (measure_ne_top μ F) (measure_mono hS)
  have hpos := (hp (P ∩ F) (hP.inter hF)).trans (mono _ inter_subset_right)
  have hneg := (hp (N ∩ F) (hN.inter hF)).trans (mono _ inter_subset_right)
  have hsplit : (∫ x in F, |f x| ∂μ) =
      (∫ x in P ∩ F, f x ∂μ) - (∫ x in N ∩ F, f x ∂μ) := by
    have hFi : IntegrableOn f F μ := hi.integrableOn
    have hh := integral_norm_eq_pos_sub_neg hFi
    change (∫ x, ‖f x‖ ∂(μ.restrict F)) =
      (∫ x, f x ∂((μ.restrict F).restrict P)) -
      (∫ x, f x ∂((μ.restrict F).restrict N)) at hh
    rw [Measure.restrict_restrict hP, Measure.restrict_restrict hN] at hh
    simpa only [Real.norm_eq_abs] using hh
  rw [hsplit]
  linarith [(abs_le.mp hpos).2, (abs_le.mp hneg).1]

/-- Restricted absolute integral from Gram testing. -/
theorem gram_restricted_abs (μ : Measure X) [IsFiniteMeasure μ]
    (v : Set X → H) (T : Set X → X → ℝ)
    {J : ℝ} (hJ : 0 ≤ J)
    (ht : ∀ E, MeasurableSet E → ‖v E‖ ^ 2 ≤ J * μ.real E)
    (hp : ∀ E F, MeasurableSet E → MeasurableSet F →
      (∫ x in F, T E x ∂μ) = @inner ℝ H _ (v E) (v F))
    (E F : Set X) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hm : Measurable (T E)) (hi : Integrable (T E) μ) :
    (∫ x in F, |T E x| ∂μ) ≤
      2 * J * Real.sqrt (μ.real E) * Real.sqrt (μ.real F) := by
  have hh := restricted_abs μ (T E) hm hi
    (A := J * Real.sqrt (μ.real E)) (by positivity)
    (fun S hS => by rw [hp E S hE hS]; exact gram_pair μ v hJ ht hE hS) F hF
  convert hh using 1 <;> ring

/-- Elementary division of t*m ≤ A*sqrt(m), including zero mass. -/
theorem sqrt_mass_division {t m A : ℝ} (ht : 0 < t)
    (hm : 0 ≤ m) (hA : 0 ≤ A) (h : t * m ≤ A * Real.sqrt m) :
    m ≤ A ^ 2 / t ^ 2 := by
  by_cases hz : m = 0
  · rw [hz]; positivity
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 (lt_of_le_of_ne hm (Ne.symm hz))
  have hs2 : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm
  have hle : t * Real.sqrt m ≤ A := by
    apply (mul_le_mul_iff_left₀ hs).mp
    calc
      (t * Real.sqrt m) * Real.sqrt m = t * m := by rw [mul_assoc, hs2]
      _ ≤ A * Real.sqrt m := h
  apply (le_div_iff₀ (by positivity : 0 < t ^ 2)).2
  calc
    m * t ^ 2 = (t * Real.sqrt m) ^ 2 := by
      rw [mul_pow, pow_two (Real.sqrt m), hs2] <;> ring
    _ ≤ A ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hle)
        (add_nonneg hA (mul_nonneg ht.le hs.le))]

/-- Weak-L2 distribution estimate from the absolute integral test.
Use non-strict superlevel sets, which also bound strict superlevels. -/
theorem weak_two_of_restricted_abs (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hm : Measurable f) (hi : Integrable f μ)
    {A : ℝ} (hA : 0 ≤ A)
    (hp : ∀ F : Set X, MeasurableSet F →
      (∫ x in F, |f x| ∂μ) ≤ A * Real.sqrt (μ.real F))
    {t : ℝ} (ht : 0 < t) :
    μ.real {x | t ≤ |f x|} ≤ A ^ 2 / t ^ 2 := by
  let F : Set X := {x | t ≤ |f x|}
  have hF : MeasurableSet F := measurableSet_le measurable_const hm.abs
  have hc : IntegrableOn (fun _ : X => t) F μ := integrable_const t
  have hfi : IntegrableOn (fun x => |f x|) F μ := hi.abs.integrableOn
  have hmono := setIntegral_mono_on hc hfi hF
    (fun x (hx : x ∈ F) => hx)
  have he : t * μ.real F ≤ ∫ x in F, |f x| ∂μ := by
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hmono
  exact sqrt_mass_division ht ENNReal.toReal_nonneg hA (he.trans (hp F hF))

end Mazya60.Direct
#print axioms Mazya60.Direct.gram_pair
#print axioms Mazya60.Direct.restricted_abs
#print axioms Mazya60.Direct.gram_restricted_abs
#print axioms Mazya60.Direct.weak_two_of_restricted_abs
