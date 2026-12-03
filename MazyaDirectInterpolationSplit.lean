
import Mathlib
import MazyaDirectInterpolationInput
import MazyaDirectInterpolation
import MazyaDirectWeakOne
import MazyaDirectApproximationCells

open Set Metric MeasureTheory Filter
open scoped ENNReal BigOperators Topology

noncomputable section

namespace Mazya60.Direct

section Split

variable {X : Type*}
  [MetricSpace X]
  [SecondCountableTopology X]
  [MeasurableSpace X]
  [BorelSpace X]

/-- The low part of a nonnegative input. -/
def directLow (f : X → ℝ) (t : ℝ) : X → ℝ :=
  fun x => min (f x) t

/-- The high part of a nonnegative input. -/
def directHigh (f : X → ℝ) (t : ℝ) : X → ℝ :=
  fun x => max (f x - t) 0


theorem directLow_measurable
    (f : X → ℝ) (hf : Measurable f)
    (t : ℝ) :
    Measurable (directLow f t) :=
  hf.min measurable_const


theorem directHigh_measurable
    (f : X → ℝ) (hf : Measurable f)
    (t : ℝ) :
    Measurable (directHigh f t) :=
  (hf.sub measurable_const).max measurable_const


theorem directLow_nonneg
    (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x)
    {t : ℝ} (ht : 0 ≤ t)
    (x : X) :
    0 ≤ directLow f t x := by
  unfold directLow
  exact le_min (hf x) ht


theorem directHigh_nonneg
    (f : X → ℝ) (t : ℝ) (x : X) :
    0 ≤ directHigh f t x := by
  unfold directHigh
  exact le_max_right _ _


theorem directLow_le_level
    (f : X → ℝ) (t : ℝ) (x : X) :
    directLow f t x ≤ t := by
  unfold directLow
  exact min_le_right _ _


theorem directHigh_le_input
    (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x)
    {t : ℝ} (ht : 0 ≤ t)
    (x : X) :
    directHigh f t x ≤ f x := by
  unfold directHigh
  exact max_le (by linarith) (hf x)


/-- Exact decomposition of the original input. -/
theorem directLow_add_high
    (f : X → ℝ) (t : ℝ) (x : X) :
    directLow f t x + directHigh f t x =
      f x := by
  unfold directLow directHigh
  by_cases h : f x ≤ t
  · rw [min_eq_left h,
      max_eq_right (sub_nonpos.mpr h)]
    ring
  · have h' : t ≤ f x :=
      le_of_lt (lt_of_not_ge h)
    rw [min_eq_right h',
      max_eq_left (sub_nonneg.mpr h')]
    ring


/-- Below the truncation level, the low part
    has exactly the original distribution. -/
theorem directLow_tail_eq
    (f : X → ℝ)
    {s t : ℝ} (hst : s < t) :
    {x | s < directLow f t x} =
      {x | s < f x} := by
  ext x
  change s < min (f x) t ↔ s < f x
  constructor
  · intro h
    exact h.trans_le (min_le_left _ _)
  · intro h
    exact lt_min h hst


/-- At and above the truncation level,
    the low-part distribution vanishes. -/
theorem directLow_tail_empty
    (f : X → ℝ)
    {s t : ℝ} (hst : t ≤ s) :
    {x | s < directLow f t x} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  change s < directLow f t x at hx
  exact
    (not_lt_of_ge
      ((directLow_le_level f t x).trans hst))
      hx


/-- The integrated Lorentz distribution of the low
    part is exactly the original distribution
    integrated up to the truncation level.

    The exceptional endpoint s=t has zero
    Lebesgue measure. -/
theorem directLow_lorentz_eq
    (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ)
    {t : ℝ} (ht : 0 < t) :
    directLorentzInput μ (directLow f t) t =
      ∫ s in Ioc (0 : ℝ) t,
        Real.sqrt (μ.real {x | s < f x}) := by
  unfold directLorentzInput

  have hne :
      ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) t)),
        s ≠ t := by
    have h :
        ∀ᵐ s ∂(volume : Measure ℝ),
          s ≠ t := by
      have hz :
          (volume : Measure ℝ) {t} = 0 :=
        measure_singleton t
      change
        (volume : Measure ℝ)
          {s | ¬ s ≠ t} = 0
      simpa using hz
    exact ae_restrict_of_ae h

  apply integral_congr_ae

  filter_upwards
    [ae_restrict_mem measurableSet_Ioc, hne]
    with s hs hst

  have hlt : s < t :=
    lt_of_le_of_ne hs.2 hst

  rw [directLow_tail_eq f hlt]


/-- The high part vanishes outside {f > t}
    and is bounded by f on that set. -/
theorem directHigh_le_indicator
    (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x)
    {t : ℝ} (ht : 0 ≤ t)
    (x : X) :
    directHigh f t x ≤
      {x | t < f x}.indicator f x := by
  by_cases hx : t < f x
  · have hx' : x ∈ {x | t < f x} := hx
    rw [Set.indicator_of_mem hx']
    exact directHigh_le_input f hf ht x
  · have hx' : x ∉ {x | t < f x} := hx
    rw [Set.indicator_of_notMem hx']
    unfold directHigh
    rw [max_eq_right
      (sub_nonpos.mpr (le_of_not_gt hx))]


/-- The high-part L¹ mass is bounded by
    the original tail mass. -/
theorem directHigh_integral_le
    (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ)
    (hfm : Measurable f)
    (hf₀ : ∀ x, 0 ≤ f x)
    {M : ℝ}
    (hf : ∀ x, f x ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, directHigh f t x ∂μ) ≤
      ∫ x in {x | t < f x}, f x ∂μ := by
  have hfi : Integrable f μ := by
    refine (integrable_const M).mono'
      hfm.aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,
      abs_of_nonneg (hf₀ x)]
    exact hf x

  have hhigh : Integrable (directHigh f t) μ := by
    refine hfi.mono'
      (directHigh_measurable
        f hfm t).aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,
      abs_of_nonneg
        (directHigh_nonneg f t x)]
    exact directHigh_le_input f hf₀ ht x

  have hE : MeasurableSet {x | t < f x} :=
    measurableSet_lt measurable_const hfm

  rw [← integral_indicator hE]
  exact integral_mono hhigh
    (hfi.indicator hE)
    (directHigh_le_indicator f hf₀ ht)


/-- The operator respects the low/high
    decomposition. -/
theorem directApply_low_high
    (μ : Measure X)
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hrow : ∀ x, Integrable (K x) μ)
    (f : X → ℝ)
    (hfm : Measurable f)
    (hf₀ : ∀ x, 0 ≤ f x)
    {M : ℝ}
    (hf : ∀ x, f x ≤ M)
    {t : ℝ} (ht : 0 ≤ t)
    (x : X) :
    directApply μ K f x =
      directApply μ K (directLow f t) x +
        directApply μ K (directHigh f t) x := by
  have hlow :
      ∀ y, |directLow f t y| ≤ t := by
    intro y
    rw [abs_of_nonneg
      (directLow_nonneg f hf₀ ht y)]
    exact directLow_le_level f t y

  have hhigh :
      ∀ y, |directHigh f t y| ≤ M := by
    intro y
    rw [abs_of_nonneg
      (directHigh_nonneg f t y)]
    exact
      (directHigh_le_input f hf₀ ht y).trans
        (hf y)

  have he :
      f = fun y =>
        directLow f t y + directHigh f t y := by
    funext y
    exact (directLow_add_high f t y).symm

  calc
    _ = directApply μ K
          (fun y =>
            directLow f t y +
              directHigh f t y) x :=
      congrArg (fun g => directApply μ K g x) he
    _ = _ :=
      directApply_add μ K hK hrow
        (directLow f t) (directHigh f t)
        (directLow_measurable f hfm t)
        (directHigh_measurable f hfm t)
        hlow hhigh x


/-- The full distribution inequality used in the
    strong L^(3/2) interpolation proof.

    All endpoint assumptions refer only to
    weak-type estimates, not strong Lp bounds. -/
theorem direct_interpolation_distribution
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hrow : ∀ x, Integrable (K x) μ)
    {A J : ℝ}
    (hA : 0 ≤ A)
    (hJ : 0 ≤ J)

    (hweak : ∀ (g : X → ℝ),
      Measurable g →
      (∀ x, 0 ≤ g x) →
      (∃ M : ℝ, 0 ≤ M ∧
        ∀ x, |g x| ≤ M) →
      ∀ t > 0,
        μ.real {x |
          t < |directApply μ K g x|} ≤
          A * (∫ x, g x ∂μ) / t)

    (hlorentz : ∀ (g : X → ℝ),
      Measurable g →
      ∀ M : ℝ, 0 ≤ M →
      (∀ x, 0 ≤ g x) →
      (∀ x, g x ≤ M) →
      ∀ t > 0,
        μ.real {x |
          t < |directApply μ K g x|} ≤
          (2 * J *
            directLorentzInput μ g M)^2 /
              t^2)

    (f : X → ℝ)
    (hfm : Measurable f)
    (hf₀ : ∀ x, 0 ≤ f x)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hf : ∀ x, f x ≤ M)
    {t : ℝ}
    (ht : 0 < t) :

    μ.real {x |
      2*t < |directApply μ K f x|} ≤

      A / t *
        (∫ x in {x | t < f x}, f x ∂μ) +

      (2 * J)^2 / t^2 *
        (∫ s in Ioc (0 : ℝ) t,
          Real.sqrt
            (μ.real {x | s < f x}))^2 := by

  let g := directLow f t
  let h := directHigh f t

  have hgm : Measurable g :=
    directLow_measurable f hfm t

  have hhm : Measurable h :=
    directHigh_measurable f hfm t

  have hg₀ (x : X) : 0 ≤ g x :=
    directLow_nonneg f hf₀ ht.le x

  have hh₀ (x : X) : 0 ≤ h x :=
    directHigh_nonneg f t x

  have hgt (x : X) : g x ≤ t :=
    directLow_le_level f t x

  have hhM (x : X) : |h x| ≤ M := by
    rw [abs_of_nonneg (hh₀ x)]
    exact
      (directHigh_le_input f hf₀ ht.le x).trans
        (hf x)

  have hsplit (x : X) :
      directApply μ K f x =
        directApply μ K g x +
          directApply μ K h x :=
    directApply_low_high
      μ K hK hrow f hfm hf₀ hf ht.le x

  have htail :=
    direct_tail_add μ
      (directApply μ K g)
      (directApply μ K h) t

  have hgweak :=
    hlorentz g hgm t ht.le
      hg₀ hgt t ht

  have hhweak :=
    hweak h hhm hh₀
      ⟨M, hM, hhM⟩ t ht

  have hmass :=
    directHigh_integral_le
      μ f hfm hf₀ hf ht.le

  have hlor :
      directLorentzInput μ g t =
        ∫ s in Ioc (0 : ℝ) t,
          Real.sqrt (μ.real {x | s < f x}) :=
    directLow_lorentz_eq μ f ht

  rw [hlor] at hgweak

  have hhweak' :
      μ.real {x |
        t < |directApply μ K h x|} ≤
        A / t *
          (∫ x in {x | t < f x}, f x ∂μ) := by
    calc
      _ ≤ A * (∫ x, h x ∂μ) / t :=
        hhweak
      _ = A / t * (∫ x, h x ∂μ) := by
        ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left hmass
          (div_nonneg hA ht.le)

  have hgweak' :
      μ.real {x |
        t < |directApply μ K g x|} ≤
        (2 * J)^2 / t^2 *
          (∫ s in Ioc (0 : ℝ) t,
            Real.sqrt
              (μ.real {x | s < f x}))^2 := by
    calc
      _ ≤ _ := hgweak
      _ = _ := by ring

  calc
    _ = μ.real {x |
          2*t < |directApply μ K g x +
            directApply μ K h x|} := by
      simp_rw [hsplit]

    _ ≤ μ.real {x |
          t < |directApply μ K g x|} +
        μ.real {x |
          t < |directApply μ K h x|} :=
      htail

    _ ≤ _ := by
      rw [add_comm]
      exact add_le_add hhweak' hgweak'

end Split

end Mazya60.Direct

#print axioms Mazya60.Direct.directLow_lorentz_eq
#print axioms Mazya60.Direct.directHigh_integral_le
#print axioms Mazya60.Direct.directApply_low_high
#print axioms Mazya60.Direct.direct_interpolation_distribution
