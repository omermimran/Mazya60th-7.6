import Mathlib

/-!
# Mazya 60: from weak L² to restricted L¹

This standalone file proves the scalar distribution-function estimate,
then applies Mathlib's layer-cake formula. No harmonic-analysis theorem
is assumed. Integrability is explicit; in the intended bounded-weight,
compact-support reduction, smooth compactly supported derivatives are
integrable. The Riesz representation / completion step is separate.
-/

open Set MeasureTheory
open scoped ENNReal

noncomputable section
namespace Mazya60.LayerCake

/-- The inverse square tail is integrable, with the expected integral. -/
theorem inverse_square_tail {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi r, t ^ (-2 : ℝ)) = r⁻¹ := by
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr]
  norm_num [Real.rpow_neg_one]

/-- Conversion from the ordinary square to a negative real power. -/
theorem div_square_eq_rpow (B t : ℝ) (ht : 0 ≤ t) :
    B / t ^ 2 = B * t ^ (-2 : ℝ) := by
  rw [Real.rpow_neg ht, div_eq_mul_inv]
  norm_num [Real.rpow_natCast]

/-- The elementary split of the distribution integral at r > 0. -/
theorem distribution_split (F : ℝ → ℝ) {m B r : ℝ}
    (hm : 0 ≤ m) (hB : 0 ≤ B) (hr : 0 < r)
    (hn : ∀ t > 0, 0 ≤ F t)
    (hsmall : ∀ t > 0, F t ≤ m)
    (hlarge : ∀ t > 0, F t ≤ B / t ^ 2) :
    (∫ t in Ioi (0 : ℝ), F t) ≤ m * r + B / r := by
  by_cases hi : IntegrableOn F (Ioi (0 : ℝ)) volume
  · have hsub₁ : Ioc (0 : ℝ) r ⊆ Ioi 0 := fun _ ht => ht.1
    have hsub₂ : Ioi r ⊆ Ioi (0 : ℝ) := fun _ ht => hr.trans ht
    have hi₁ := hi.mono_set hsub₁
    have hi₂ := hi.mono_set hsub₂
    have hc : IntegrableOn (fun _ : ℝ => m) (Ioc 0 r) volume :=
      integrableOn_const (by simp) (by finiteness)
    have h₁ : (∫ t in Ioc (0 : ℝ) r, F t) ≤ m * r := by
      calc
        (∫ t in Ioc (0 : ℝ) r, F t) ≤ ∫ _t in Ioc (0 : ℝ) r, m :=
          setIntegral_mono_on hi₁ hc measurableSet_Ioc
            (fun t ht => hsmall t ht.1)
        _ = m * r := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hr.le]
          simp [smul_eq_mul, mul_comm]
    have hp : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi r) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hr
    have hpB : IntegrableOn (fun t : ℝ => B * t ^ (-2 : ℝ)) (Ioi r) volume :=
      hp.const_mul B
    have h₂ : (∫ t in Ioi r, F t) ≤ B / r := by
      calc
        (∫ t in Ioi r, F t) ≤ ∫ t in Ioi r, B * t ^ (-2 : ℝ) := by
          apply setIntegral_mono_on hi₂ hpB measurableSet_Ioi
          intro t ht
          rw [← div_square_eq_rpow B t (hr.trans ht).le]
          exact hlarge t (hr.trans ht)
        _ = B / r := by
          rw [integral_const_mul, inverse_square_tail hr, div_eq_mul_inv]
    have hu : Ioc (0 : ℝ) r ∪ Ioi r = Ioi 0 := by
      ext t
      constructor
      · rintro (ht | ht)
        · exact ht.1
        · exact hr.trans ht
      · intro ht
        by_cases ht' : t ≤ r
        · exact Or.inl ⟨ht, ht'⟩
        · exact Or.inr (lt_of_not_ge ht')
    have hd : Disjoint (Ioc (0 : ℝ) r) (Ioi r) := by
      rw [Set.disjoint_left]
      intro t ht ht'
      exact (not_lt_of_ge ht.2) ht'
    rw [← hu, setIntegral_union hd measurableSet_Ioi hi₁ hi₂]
    exact add_le_add h₁ h₂
  · change ¬ Integrable F (volume.restrict (Ioi (0 : ℝ))) at hi
    rw [integral_undef hi]
    exact add_nonneg (mul_nonneg hm hr.le) (div_nonneg hB hr.le)

/-- Optimized distribution estimate, including the zero cases. -/
theorem distribution_bound (F : ℝ → ℝ) {m B : ℝ}
    (hm : 0 ≤ m) (hB : 0 ≤ B)
    (hn : ∀ t > 0, 0 ≤ F t)
    (hsmall : ∀ t > 0, F t ≤ m)
    (hlarge : ∀ t > 0, F t ≤ B / t ^ 2) :
    (∫ t in Ioi (0 : ℝ), F t) ≤ 2 * Real.sqrt (B * m) := by
  by_cases hm0 : m = 0
  · have hz : ∀ t ∈ Ioi (0 : ℝ), F t = 0 := by
      intro t ht
      exact le_antisymm (by simpa [hm0] using hsmall t ht) (hn t ht)
    have he : (∫ t in Ioi (0 : ℝ), F t) = 0 := by
      calc
        _ = ∫ _t in Ioi (0 : ℝ), (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioi hz
        _ = 0 := by simp
    rw [he, hm0]
    simp
  by_cases hB0 : B = 0
  · have hz : ∀ t ∈ Ioi (0 : ℝ), F t = 0 := by
      intro t ht
      exact le_antisymm (by simpa [hB0] using hlarge t ht) (hn t ht)
    have he : (∫ t in Ioi (0 : ℝ), F t) = 0 := by
      calc
        _ = ∫ _t in Ioi (0 : ℝ), (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioi hz
        _ = 0 := by simp
    rw [he, hB0]
    simp
  have hmp : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
  have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  let s : ℝ := Real.sqrt (B * m)
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hBp hmp)
  have hs2 : s ^ 2 = B * m := Real.sq_sqrt (mul_nonneg hB hm)
  have hr : 0 < s / m := div_pos hs hmp
  have h := distribution_split F hm hB hr hn hsmall hlarge
  have he : m * (s / m) + B / (s / m) = 2 * s := by
    field_simp [hm0, ne_of_gt hs] <;> nlinarith [hs2]
  rw [he] at h
  exact h

variable {X : Type*} [MeasurableSpace X]

/-- Nonnegative integrable functions with a weak-L² distribution bound. -/
theorem nonnegative_L1_bound (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ t > 0, μ.real {x | t ≤ f x} ≤ B / t ^ 2) :
    (∫ x, f x ∂μ) ≤ 2 * Real.sqrt (B * μ.real univ) := by
  rw [hf.integral_eq_integral_meas_le (Filter.Eventually.of_forall hn)]
  apply distribution_bound (fun t => μ.real {x | t ≤ f x})
    (ENNReal.toReal_nonneg) hB
  · intro t ht
    exact ENNReal.toReal_nonneg
  · intro t ht
    exact ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ _))
  · exact hw

/-- The signed one-sided version: only positive levels are needed. -/
theorem one_sided_L1_bound (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Integrable f μ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ t > 0, μ.real {x | t ≤ f x} ≤ B / t ^ 2) :
    (∫ x, f x ∂μ) ≤ 2 * Real.sqrt (B * μ.real univ) := by
  have hp : Integrable (fun x => max (f x) 0) μ := by
    change Integrable (f ⊔ (fun _ : X => (0 : ℝ))) μ
    exact hf.sup (integrable_const 0)
  have h := nonnegative_L1_bound μ (fun x => max (f x) 0) hp
    (fun x => le_max_right _ _) hB (by
      intro t ht
      have he : {x | t ≤ max (f x) 0} = {x | t ≤ f x} := by
        ext x
        simp only [mem_setOf_eq, le_max_iff]
        simp [not_le_of_gt ht]
      rw [he]
      exact hw t ht)
  exact (integral_mono hf hp (fun x => le_max_left _ _)).trans h

/-- The signed estimate needed before the Hilbert duality step. -/
theorem signed_L1_bound (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Integrable f μ) {B : ℝ} (hB : 0 ≤ B)
    (hplus : ∀ t > 0, μ.real {x | t ≤ f x} ≤ B / t ^ 2)
    (hminus : ∀ t > 0, μ.real {x | t ≤ -f x} ≤ B / t ^ 2) :
    abs (∫ x, f x ∂μ) ≤ 2 * Real.sqrt (B * μ.real univ) := by
  have hp := one_sided_L1_bound μ f hf hB hplus
  have hm := one_sided_L1_bound μ (fun x => -f x) hf.neg hB hminus
  rw [integral_neg] at hm
  exact abs_le.mpr ⟨by linarith, hp⟩

/-- Restricting to a measurable set gives the desired estimate for a
    single indicator. The weak bounds here are on the original measure. -/
theorem restricted_signed_L1_bound (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Integrable f μ) (hfm : Measurable f)
    (E : Set X) (hE : MeasurableSet E) {B : ℝ} (hB : 0 ≤ B)
    (hplus : ∀ t > 0, μ.real {x | t ≤ f x} ≤ B / t ^ 2)
    (hminus : ∀ t > 0, μ.real {x | t ≤ -f x} ≤ B / t ^ 2) :
    abs (∫ x in E, f x ∂μ) ≤ 2 * Real.sqrt (B * μ.real E) := by
  have hmono : ∀ F : Set X, MeasurableSet F →
      (μ.restrict E).real F ≤ μ.real F := by
    intro F hF
    change ((μ.restrict E) F).toReal ≤ (μ F).toReal
    rw [Measure.restrict_apply hF]
    exact ENNReal.toReal_mono (measure_ne_top μ F) (measure_mono inter_subset_left)
  have hp : ∀ t > 0, (μ.restrict E).real {x | t ≤ f x} ≤ B / t ^ 2 := by
    intro t ht
    exact (hmono _ (measurableSet_le measurable_const hfm)).trans (hplus t ht)
  have hm : ∀ t > 0, (μ.restrict E).real {x | t ≤ -f x} ≤ B / t ^ 2 := by
    intro t ht
    exact (hmono _ (measurableSet_le measurable_const hfm.neg)).trans (hminus t ht)
  have hh := signed_L1_bound (μ.restrict E) f (hf.integrableOn) hB hp hm
  have he : (μ.restrict E).real univ = μ.real E := by
    change ((μ.restrict E) univ).toReal = (μ E).toReal
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [he] at hh
  exact hh

/-- The form used for the Hilbert-space dual estimate: take r = ‖u‖. -/
theorem restricted_L1_energy_bound (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Integrable f μ) (hfm : Measurable f)
    (E : Set X) (hE : MeasurableSet E) {A r : ℝ}
    (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hplus : ∀ t > 0, μ.real {x | t ≤ f x} ≤ A * r ^ 2 / t ^ 2)
    (hminus : ∀ t > 0, μ.real {x | t ≤ -f x} ≤ A * r ^ 2 / t ^ 2) :
    abs (∫ x in E, f x ∂μ) ≤ 2 * Real.sqrt (A * μ.real E) * r := by
  have h := restricted_signed_L1_bound μ f hf hfm E hE
    (mul_nonneg hA (sq_nonneg r)) hplus hminus
  have hm : 0 ≤ μ.real E := ENNReal.toReal_nonneg
  have he : A * r ^ 2 * μ.real E = (A * μ.real E) * r ^ 2 := by ring
  rw [he, Real.sqrt_mul (mul_nonneg hA hm), Real.sqrt_sq hr] at h
  simpa only [mul_assoc] using h

end Mazya60.LayerCake

#print axioms Mazya60.LayerCake.inverse_square_tail
#print axioms Mazya60.LayerCake.distribution_split
#print axioms Mazya60.LayerCake.distribution_bound
#print axioms Mazya60.LayerCake.nonnegative_L1_bound
#print axioms Mazya60.LayerCake.one_sided_L1_bound
#print axioms Mazya60.LayerCake.signed_L1_bound
#print axioms Mazya60.LayerCake.restricted_signed_L1_bound
#print axioms Mazya60.LayerCake.restricted_L1_energy_bound
