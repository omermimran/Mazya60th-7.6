
import Mathlib
import MazyaDirectInterpolation
import MazyaDirectInterpolationInput
import MazyaDirectInterpolationSplit
import MazyaDirectHardy

open Set Metric MeasureTheory Filter
open scoped ENNReal BigOperators Topology

noncomputable section

namespace Mazya60.Direct

section HardyIntegral

/-- The tail power appearing after the
    weighted Hardy estimate is integrable. -/
theorem direct_hardy_tail_integrable
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn
      (fun t : ℝ => t ^ (-5/4 : ℝ))
      (Ioi s) volume :=
  integrableOn_Ioi_rpow_of_lt
    (by norm_num) hs


/-- The difference between an open and a
    half-open interval does not affect
    its Lebesgue integral. -/
theorem direct_integral_Ioo_eq_Ioc
    (f : ℝ → ℝ)
    (t : ℝ) :
    (∫ s in Ioo (0 : ℝ) t, f s) =
      ∫ s in Ioc (0 : ℝ) t, f s := by

  rw [← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Ioc]

  apply integral_congr_ae

  have hne :
      ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
    change
      (volume : Measure ℝ)
        {s | ¬ s ≠ t} = 0
    simpa using
      (measure_singleton t :
        (volume : Measure ℝ) {t} = 0)

  filter_upwards [hne] with s hs

  have he :
      s ∈ Ioo (0 : ℝ) t ↔
        s ∈ Ioc (0 : ℝ) t := by
    constructor
    · intro h
      exact ⟨h.1, h.2.le⟩
    · intro h
      exact ⟨h.1, lt_of_le_of_ne h.2 hs⟩

  by_cases h : s ∈ Ioo (0 : ℝ) t
  · rw [Set.indicator_of_mem h,
        Set.indicator_of_mem (he.mp h)]
  · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem
          (fun h' => h (he.mpr h'))]


/-- Algebraic cancellation of the powers
    after the pointwise Hardy estimate. -/
theorem direct_hardy_outer_power
    {t : ℝ} (ht : 0 < t) :
    t ^ (-3/2 : ℝ) *
      (4 * t ^ (1/4 : ℝ)) =
        4 * t ^ (-5/4 : ℝ) := by
  calc
    _ = 4 *
        (t ^ (-3/2 : ℝ) *
          t ^ (1/4 : ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add ht]
      norm_num


/-- The full weighted Tonelli identity.

    Only the input moment is assumed integrable.
    Integrability of the iterated integral is
    proved, not assumed. -/
theorem direct_hardy_tonelli
    (D : ℝ → ℝ)
    (hDm : Measurable D)
    (hD₀ : ∀ s, 0 ≤ D s)
    (hmoment :
      IntegrableOn
        (fun s : ℝ =>
          s ^ (1/2 : ℝ) * D s)
        (Ioi 0) volume) :

    IntegrableOn
      (fun t : ℝ =>
        4 * t ^ (-5/4 : ℝ) *
          (∫ s in Ioc (0 : ℝ) t,
            s ^ (3/4 : ℝ) * D s))
      (Ioi 0) volume ∧

    (∫ t in Ioi (0 : ℝ),
      4 * t ^ (-5/4 : ℝ) *
        (∫ s in Ioc (0 : ℝ) t,
          s ^ (3/4 : ℝ) * D s)) =

      16 * (∫ s in Ioi (0 : ℝ),
        s ^ (1/2 : ℝ) * D s) := by

  let ν : Measure ℝ :=
    volume.restrict (Ioi 0)

  let R : Set (ℝ × ℝ) :=
    {p | p.1 < p.2}

  let H : ℝ × ℝ → ℝ :=
    R.indicator
      (fun p =>
        (4 * p.1 ^ (3/4 : ℝ) * D p.1) *
          p.2 ^ (-5/4 : ℝ))

  have hR : MeasurableSet R :=
    measurableSet_lt
      measurable_fst measurable_snd

  have hpow₁ :
      Measurable
        (fun s : ℝ => s ^ (3/4 : ℝ)) := by
    fun_prop

  have hpow₂ :
      Measurable
        (fun t : ℝ => t ^ (-5/4 : ℝ)) := by
    fun_prop

  have hHm : Measurable H := by
    apply Measurable.indicator _ hR
    exact
      ((measurable_const.mul
        (hpow₁.comp measurable_fst)).mul
          (hDm.comp measurable_fst)).mul
            (hpow₂.comp measurable_snd)

  have hae :
      ∀ᵐ s ∂ν, 0 < s :=
    ae_restrict_mem measurableSet_Ioi

  /- Integrate first with respect to t,
     keeping the positive variable s fixed. -/

  have hroweq (s : ℝ) :
      (fun t => H (s, t)) =
        (Ioi s).indicator
          (fun t =>
            (4 * s ^ (3/4 : ℝ) * D s) *
              t ^ (-5/4 : ℝ)) := by
    funext t
    by_cases ht : s < t <;>
      simp [H, R, ht]

  have hrestrict
      {s : ℝ} (hs : 0 < s) :
      ν.restrict (Ioi s) =
        volume.restrict (Ioi s) := by
    unfold ν
    rw [Measure.restrict_restrict
      measurableSet_Ioi]
    congr 1
    apply Set.inter_eq_left.mpr
    intro t ht
    exact hs.trans ht

  have hrow
      (s : ℝ) (hs : 0 < s) :
      Integrable (fun t => H (s, t)) ν := by
    rw [hroweq]
    apply
      (integrable_indicator_iff
        measurableSet_Ioi).mpr
    change Integrable _
      (ν.restrict (Ioi s))
    rw [hrestrict hs]
    exact
      (direct_hardy_tail_integrable hs).const_mul
        (4 * s ^ (3/4 : ℝ) * D s)

  have hinner
      (s : ℝ) (hs : 0 < s) :
      (∫ t, H (s, t) ∂ν) =
        16 * (s ^ (1/2 : ℝ) * D s) := by

    rw [hroweq,
        integral_indicator measurableSet_Ioi]

    change
      (∫ t,
        (4 * s ^ (3/4 : ℝ) * D s) *
          t ^ (-5/4 : ℝ)
          ∂(ν.restrict (Ioi s))) = _

    rw [hrestrict hs,
        integral_const_mul]

    change
      (4 * s ^ (3/4 : ℝ) * D s) *
        (∫ t in Ioi s,
          t ^ (-5/4 : ℝ)) = _

    rw [tail_minus_five_fourths hs]

    calc
      _ =
        (4 * s ^ (3/4 : ℝ) *
          (4 * s ^ (-1/4 : ℝ))) *
            D s := by ring
      _ = _ := by
        rw [hardy_weight_cancel hs]
        ring

  have hnonneg
      (s t : ℝ)
      (hs : 0 < s)
      (ht : 0 < t) :
      0 ≤ H (s, t) := by
    by_cases hst : s < t
    · have he :
          H (s, t) =
            (4 * s ^ (3/4 : ℝ) * D s) *
              t ^ (-5/4 : ℝ) := by
        simp [H, R, hst]
      rw [he]
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg (by norm_num)
            (Real.rpow_nonneg hs.le _))
          (hD₀ s))
        (Real.rpow_nonneg ht.le _)
    · simp [H, R, hst]

  have hnorminner
      (s : ℝ) (hs : 0 < s) :
      (∫ t, ‖H (s, t)‖ ∂ν) =
        16 * (s ^ (1/2 : ℝ) * D s) := by

    calc
      _ = ∫ t, H (s, t) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hae] with t ht
        exact
          (Real.norm_eq_abs _).trans
            (abs_of_nonneg
              (hnonneg s t hs ht))
      _ = _ := hinner s hs

  /- Establish product integrability using
     the already integrable input moment. -/

  have hprod :
      Integrable H (ν.prod ν) := by

    apply
      (integrable_prod_iff
        hHm.aestronglyMeasurable).2

    constructor

    · filter_upwards [hae] with s hs
      exact hrow s hs

    · have hi :
          Integrable
            (fun s : ℝ =>
              16 * (s ^ (1/2 : ℝ) * D s))
            ν :=
        hmoment.const_mul 16

      refine hi.congr ?_

      filter_upwards [hae] with s hs

      exact (hnorminner s hs).symm

  /- Now compute the integral in the other
     direction, keeping t fixed. -/

  have hcoleq (t : ℝ) :
      (fun s => H (s, t)) =
        (Iio t).indicator
          (fun s =>
            (4 * s ^ (3/4 : ℝ) * D s) *
              t ^ (-5/4 : ℝ)) := by
    funext s
    by_cases hs : s < t <;>
      simp [H, R, hs]

  have houter (t : ℝ) :
      (∫ s, H (s, t) ∂ν) =
        4 * t ^ (-5/4 : ℝ) *
          (∫ s in Ioc (0 : ℝ) t,
            s ^ (3/4 : ℝ) * D s) := by

    rw [hcoleq,
        integral_indicator measurableSet_Iio]

    have hset :
        Iio t ∩ Ioi (0 : ℝ) =
          Ioo 0 t := by
      ext s
      constructor
      · intro hs
        exact ⟨hs.2, hs.1⟩
      · intro hs
        exact ⟨hs.2, hs.1⟩

    have hν :
        ν.restrict (Iio t) =
          volume.restrict (Ioo 0 t) := by
      unfold ν
      rw [Measure.restrict_restrict
        measurableSet_Iio, hset]

    rw [hν]

    have he :
        (fun s : ℝ =>
          (4 * s ^ (3/4 : ℝ) * D s) *
            t ^ (-5/4 : ℝ)) =
          fun s =>
            (4 * t ^ (-5/4 : ℝ)) *
              (s ^ (3/4 : ℝ) * D s) := by
      funext s
      ring

    rw [he, integral_const_mul]

    rw [direct_integral_Ioo_eq_Ioc]

  have houteri :
      Integrable
        (fun t => ∫ s, H (s, t) ∂ν)
        ν :=
    hprod.swap.integral_prod_left

  have hmajor :
      Integrable
        (fun t : ℝ =>
          4 * t ^ (-5/4 : ℝ) *
            (∫ s in Ioc (0 : ℝ) t,
              s ^ (3/4 : ℝ) * D s))
        ν := by

    exact houteri.congr
      (Eventually.of_forall houter)

  refine ⟨hmajor, ?_⟩

  change
    (∫ t,
      4 * t ^ (-5/4 : ℝ) *
        (∫ s in Ioc (0 : ℝ) t,
          s ^ (3/4 : ℝ) * D s) ∂ν) =
      16 * (∫ s,
        s ^ (1/2 : ℝ) * D s ∂ν)

  calc
    _ = ∫ t, ∫ s, H (s, t) ∂ν ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall
        (fun t => (houter t).symm)

    _ = ∫ s, ∫ t, H (s, t) ∂ν ∂ν :=
      integral_integral_swap hprod.swap

    _ = ∫ s,
        16 * (s ^ (1/2 : ℝ) * D s) ∂ν := by

      apply integral_congr_ae
      filter_upwards [hae] with s hs
      exact hinner s hs

    _ = _ := integral_const_mul _ _


/-- The complete integrated Hardy estimate.

    Both integrability and the quantitative
    bound are conclusions of the theorem. -/
theorem direct_hardy_integrated
    (D : ℝ → ℝ)
    (hDm : Measurable D)
    (hD₀ : ∀ s, 0 ≤ D s)
    {L : ℝ}
    (hL : 0 ≤ L)
    (hD : ∀ s, D s ≤ L)
    (hmoment :
      IntegrableOn
        (fun s : ℝ =>
          s ^ (1/2 : ℝ) * D s)
        (Ioi 0) volume) :

    IntegrableOn
      (fun t : ℝ =>
        t ^ (-3/2 : ℝ) *
          (∫ s in Ioc (0 : ℝ) t,
            Real.sqrt (D s))^2)
      (Ioi 0) volume ∧

    (∫ t in Ioi (0 : ℝ),
      t ^ (-3/2 : ℝ) *
        (∫ s in Ioc (0 : ℝ) t,
          Real.sqrt (D s))^2) ≤

      16 * (∫ s in Ioi (0 : ℝ),
        s ^ (1/2 : ℝ) * D s) := by

  let ν : Measure ℝ :=
    volume.restrict (Ioi 0)

  let P : ℝ → ℝ :=
    fun t =>
      t ^ (-3/2 : ℝ) *
        (∫ s in Ioc (0 : ℝ) t,
          Real.sqrt (D s))^2

  let Q : ℝ → ℝ :=
    fun t =>
      4 * t ^ (-5/4 : ℝ) *
        (∫ s in Ioc (0 : ℝ) t,
          s ^ (3/4 : ℝ) * D s)

  obtain ⟨hQi, hQeq⟩ :=
    direct_hardy_tonelli D hDm hD₀ hmoment

  have hQi' : Integrable Q ν := hQi

  have hae :
      ∀ᵐ t ∂ν, 0 < t :=
    ae_restrict_mem measurableSet_Ioi

  /- Measurability of the cumulative integral
     follows from its monotonicity. -/

  let F : ℝ → ℝ :=
    fun t =>
      ∫ s in Ioc (0 : ℝ) t,
        Real.sqrt (D s)

  have hFi (t : ℝ) :
      IntegrableOn
        (fun s => Real.sqrt (D s))
        (Ioc 0 t) volume := by

    let σ : Measure ℝ :=
      volume.restrict (Ioc 0 t)

    letI : IsFiniteMeasure σ := ⟨by
      change
        volume.restrict (Ioc (0 : ℝ) t)
          univ < ⊤
      rw [Measure.restrict_apply_univ]
      simp [Real.volume_Ioc]⟩

    change Integrable _ σ

    refine
      (integrable_const (Real.sqrt L)).mono'
        (Real.continuous_sqrt.measurable.comp
          hDm).aestronglyMeasurable ?_

    apply Eventually.of_forall
    intro s

    rw [Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]

    exact Real.sqrt_le_sqrt (hD s)

  have hFmono : Monotone F := by
    intro a b hab
    unfold F
    exact setIntegral_mono_set
      (hFi b)
      (Eventually.of_forall
        fun s => Real.sqrt_nonneg (D s))
      (Eventually.of_forall
        fun s hs => ⟨hs.1, hs.2.trans hab⟩)

  have hFm : Measurable F :=
    hFmono.measurable

  have hpmeas :
      Measurable
        (fun t : ℝ => t ^ (-3/2 : ℝ)) := by
    fun_prop

  have hPm : Measurable P := by
    change Measurable
      (fun t : ℝ =>
        t ^ (-3/2 : ℝ) * (F t)^2)
    exact hpmeas.mul (hFm.pow_const 2)

  have hP₀ (t : ℝ) (ht : 0 < t) :
      0 ≤ P t :=
    mul_nonneg
      (Real.rpow_nonneg ht.le _)
      (sq_nonneg _)

  have hPQ (t : ℝ) (ht : 0 < t) :
      P t ≤ Q t := by

    have hh :=
      direct_hardy_pointwise
        D hDm hD₀ hL hD ht

    unfold P Q

    calc
      _ ≤
        t ^ (-3/2 : ℝ) *
          (4 * t ^ (1/4 : ℝ) *
            (∫ s in Ioc (0 : ℝ) t,
              s ^ (3/4 : ℝ) * D s)) :=
        mul_le_mul_of_nonneg_left
          hh (Real.rpow_nonneg ht.le _)

      _ =
        (t ^ (-3/2 : ℝ) *
          (4 * t ^ (1/4 : ℝ))) *
            (∫ s in Ioc (0 : ℝ) t,
              s ^ (3/4 : ℝ) * D s) := by ring

      _ = _ := by
        rw [direct_hardy_outer_power ht]

  have hPi : Integrable P ν := by

    refine hQi'.mono'
      hPm.aestronglyMeasurable ?_

    filter_upwards [hae] with t ht

    rw [Real.norm_eq_abs,
      abs_of_nonneg (hP₀ t ht)]

    exact hPQ t ht

  refine ⟨hPi, ?_⟩

  change
    (∫ t, P t ∂ν) ≤
      16 * (∫ s in Ioi (0 : ℝ),
        s ^ (1/2 : ℝ) * D s)

  calc
    _ ≤ ∫ t, Q t ∂ν := by
      apply integral_mono_ae hPi hQi'
      filter_upwards [hae] with t ht
      exact hPQ t ht

    _ = _ := hQeq

end HardyIntegral

end Mazya60.Direct

#print axioms Mazya60.Direct.direct_hardy_tail_integrable
#print axioms Mazya60.Direct.direct_integral_Ioo_eq_Ioc
#print axioms Mazya60.Direct.direct_hardy_outer_power
#print axioms Mazya60.Direct.direct_hardy_tonelli
#print axioms Mazya60.Direct.direct_hardy_integrated
