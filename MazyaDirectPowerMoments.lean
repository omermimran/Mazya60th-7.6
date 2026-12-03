
import Mathlib
import MazyaDirectInterpolation
import MazyaDirectInterpolationInput
import MazyaDirectInterpolationSplit
import MazyaDirectHardy
import MazyaDirectHardyIntegral

open Set Metric MeasureTheory Filter
open scoped ENNReal BigOperators Topology

noncomputable section

namespace Mazya60.Direct

section ScalarMoments

/-- The elementary head integral for the
    positive half-power. -/
theorem direct_head_positive_half
    {a : ℝ} (ha : 0 ≤ a) :
    (∫ t in Ioc (0 : ℝ) a,
      t ^ (1/2 : ℝ)) =
        (2/3 : ℝ) * a ^ (3/2 : ℝ) := by
  rw [← intervalIntegral.integral_of_le ha]
  rw [integral_rpow
    (Or.inl (by norm_num : -1 < (1/2 : ℝ)))]
  norm_num
  <;> ring


/-- Integrate the half-power on an open interval. -/
theorem direct_head_positive_half_open
    {a : ℝ} (ha : 0 ≤ a) :
    (∫ t in Ioo (0 : ℝ) a,
      t ^ (1/2 : ℝ)) =
        (2/3 : ℝ) * a ^ (3/2 : ℝ) := by
  rw [direct_integral_Ioo_eq_Ioc]
  exact direct_head_positive_half ha


/-- Integrate the negative half-power,
    including the zero-endpoint case. -/
theorem direct_head_negative_half_open
    {a : ℝ} (ha : 0 ≤ a) :
    (∫ t in Ioo (0 : ℝ) a,
      t ^ (-1/2 : ℝ)) =
        2 * a ^ (1/2 : ℝ) := by
  rw [direct_integral_Ioo_eq_Ioc]
  rcases eq_or_lt_of_le ha with h | h
  · subst a
    simp
  · exact direct_head_half_set h


/-- Integrability of powers on an open interval
    with a nonnegative upper endpoint. -/
theorem direct_power_integrable_open
    {a b : ℝ}
    (ha : 0 ≤ a)
    (hb : -1 < b) :
    IntegrableOn
      (fun t : ℝ => t ^ b)
      (Ioo 0 a) volume := by
  rcases eq_or_lt_of_le ha with h | h
  · subst a
    simp
  · exact
      (direct_power_integrable h hb).mono_set
        Ioo_subset_Ioc_self


/-- The algebraic identity for the high-part
    moment. -/
theorem direct_high_moment_algebra
    {a : ℝ} (ha : 0 ≤ a) :
    a * (2 * a ^ (1/2 : ℝ)) =
      2 * a ^ (3/2 : ℝ) := by
  rcases eq_or_lt_of_le ha with h | h
  · subst a
    norm_num
  · calc
      _ = 2 * (a ^ (1 : ℝ) *
          a ^ (1/2 : ℝ)) := by
        rw [Real.rpow_one]
        ring
      _ = _ := by
        rw [← Real.rpow_add h]
        norm_num

end ScalarMoments


section PowerMoments

variable {X : Type*} [MeasurableSpace X]

/-- A bounded nonnegative measurable function
    has an integrable three-halves power on
    a finite measure space. -/
theorem direct_three_halves_integrable
    (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ)
    (hfm : Measurable f)
    (hf₀ : ∀ x, 0 ≤ f x)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hf : ∀ x, f x ≤ M) :
    Integrable
      (fun x => (f x) ^ (3/2 : ℝ)) μ := by

  have hm :
      Measurable
        (fun x => (f x) ^ (3/2 : ℝ)) := by
    fun_prop

  refine
    (integrable_const (M ^ (3/2 : ℝ))).mono'
      hm.aestronglyMeasurable ?_

  apply Eventually.of_forall
  intro x

  rw [Real.norm_eq_abs,
    abs_of_nonneg
      (Real.rpow_nonneg (hf₀ x) _)]

  exact Real.rpow_le_rpow
    (hf₀ x) (hf x) (by norm_num)


/-- Tonelli's theorem for weighted tail integrals.

    The input variable is integrated against μ.
    The level variable is integrated on (0,∞).

    The result establishes both integrability
    and the identity of the two iterated integrals. -/
theorem direct_weighted_tail_tonelli
    (μ : Measure X) [IsFiniteMeasure μ]
    (f w : X → ℝ)
    (hfm : Measurable f)
    (hwm : Measurable w)
    (hf₀ : ∀ x, 0 ≤ f x)
    (hw₀ : ∀ x, 0 ≤ w x)
    {b : ℝ}
    (hb : -1 < b)
    (hmoment :
      Integrable
        (fun x =>
          w x *
            (∫ s in Ioo (0 : ℝ) (f x),
              s ^ b)) μ) :

    IntegrableOn
      (fun t : ℝ =>
        t ^ b *
          (∫ x in {x | t < f x}, w x ∂μ))
      (Ioi 0) volume ∧

    (∫ t in Ioi (0 : ℝ),
      t ^ b *
        (∫ x in {x | t < f x}, w x ∂μ)) =

      ∫ x,
        w x *
          (∫ s in Ioo (0 : ℝ) (f x),
            s ^ b) ∂μ := by

  let ν : Measure ℝ :=
    volume.restrict (Ioi 0)

  let R : Set (X × ℝ) :=
    {p | p.2 < f p.1}

  let H : X × ℝ → ℝ :=
    R.indicator
      (fun p => w p.1 * p.2 ^ b)

  have hR : MeasurableSet R :=
    measurableSet_lt measurable_snd
      (hfm.comp measurable_fst)

  have hp :
      Measurable (fun t : ℝ => t ^ b) := by
    fun_prop

  have hHm : Measurable H :=
    ((hwm.comp measurable_fst).mul
      (hp.comp measurable_snd)).indicator hR

  have hae :
      ∀ᵐ t ∂ν, 0 < t :=
    ae_restrict_mem measurableSet_Ioi

  have hroweq (x : X) :
      (fun t => H (x, t)) =
        (Iio (f x)).indicator
          (fun t => w x * t ^ b) := by
    funext t
    by_cases ht : t < f x <;>
      simp [H, R, ht]

  have hrestrict (x : X) :
      ν.restrict (Iio (f x)) =
        volume.restrict (Ioo 0 (f x)) := by
    unfold ν
    rw [Measure.restrict_restrict
      measurableSet_Iio]
    congr 1
    ext t
    constructor
    · intro ht
      exact ⟨ht.2, ht.1⟩
    · intro ht
      exact ⟨ht.2, ht.1⟩

  have hrow (x : X) :
      Integrable (fun t => H (x, t)) ν := by

    rw [hroweq]

    apply
      (integrable_indicator_iff
        measurableSet_Iio).mpr

    change Integrable _
      (ν.restrict (Iio (f x)))

    rw [hrestrict]

    exact
      (direct_power_integrable_open
        (hf₀ x) hb).const_mul (w x)

  have hinner (x : X) :
      (∫ t, H (x, t) ∂ν) =
        w x *
          (∫ t in Ioo (0 : ℝ) (f x),
            t ^ b) := by

    rw [hroweq,
      integral_indicator measurableSet_Iio]

    change
      (∫ t, w x * t ^ b
        ∂(ν.restrict (Iio (f x)))) = _

    rw [hrestrict, integral_const_mul]

  have hH₀ (x : X) (t : ℝ)
      (ht : 0 < t) :
      0 ≤ H (x, t) := by
    by_cases h : t < f x
    · have he :
          H (x, t) = w x * t ^ b := by
        simp [H, R, h]
      rw [he]
      exact mul_nonneg (hw₀ x)
        (Real.rpow_nonneg ht.le _)
    · simp [H, R, h]

  have hnorminner (x : X) :
      (∫ t, ‖H (x, t)‖ ∂ν) =
        w x *
          (∫ t in Ioo (0 : ℝ) (f x),
            t ^ b) := by

    calc
      _ = ∫ t, H (x, t) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hae] with t ht
        exact
          (Real.norm_eq_abs _).trans
            (abs_of_nonneg (hH₀ x t ht))
      _ = _ := hinner x

  have hprod :
      Integrable H (μ.prod ν) := by

    apply
      (integrable_prod_iff
        hHm.aestronglyMeasurable).2

    refine ⟨Eventually.of_forall hrow, ?_⟩

    exact hmoment.congr
      (Eventually.of_forall
        fun x => (hnorminner x).symm)

  have hcoleq (t : ℝ) :
      (fun x => H (x, t)) =
        {x | t < f x}.indicator
          (fun x => w x * t ^ b) := by
    funext x
    by_cases ht : t < f x <;>
      simp [H, R, ht]

  have houter (t : ℝ) :
      (∫ x, H (x, t) ∂μ) =
        t ^ b *
          (∫ x in {x | t < f x},
            w x ∂μ) := by

    rw [hcoleq,
      integral_indicator
        (measurableSet_lt measurable_const hfm)]

    rw [integral_mul_const]

    ring

  have houteri :
      Integrable
        (fun t => ∫ x, H (x, t) ∂μ)
        ν :=
    hprod.swap.integral_prod_left

  have hresult :
      Integrable
        (fun t : ℝ =>
          t ^ b *
            (∫ x in {x | t < f x},
              w x ∂μ))
        ν :=
    houteri.congr
      (Eventually.of_forall houter)

  refine ⟨hresult, ?_⟩

  change
    (∫ t,
      t ^ b *
        (∫ x in {x | t < f x},
          w x ∂μ) ∂ν) = _

  calc
    _ = ∫ t, ∫ x, H (x, t) ∂μ ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall
        (fun t => (houter t).symm)

    _ = ∫ x, ∫ t, H (x, t) ∂ν ∂μ :=
      integral_integral_swap hprod.swap

    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall hinner


/-- The three-halves distribution moment.

    This discharges the moment integrability
    hypothesis of direct_hardy_integrated. -/
theorem direct_distribution_three_halves
    (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ)
    (hfm : Measurable f)
    (hf₀ : ∀ x, 0 ≤ f x)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hf : ∀ x, f x ≤ M) :

    IntegrableOn
      (fun t : ℝ =>
        t ^ (1/2 : ℝ) *
          directDistribution μ f t)
      (Ioi 0) volume ∧

    (∫ t in Ioi (0 : ℝ),
      t ^ (1/2 : ℝ) *
        directDistribution μ f t) =

      (2/3 : ℝ) *
        (∫ x, (f x) ^ (3/2 : ℝ) ∂μ) := by

  have hfi :=
    direct_three_halves_integrable
      μ f hfm hf₀ hM hf

  have he (x : X) :
      (1 : ℝ) *
        (∫ t in Ioo (0 : ℝ) (f x),
          t ^ (1/2 : ℝ)) =
        (2/3 : ℝ) * (f x) ^ (3/2 : ℝ) := by

    rw [one_mul,
      direct_head_positive_half_open (hf₀ x)]

  have hm :
      Integrable
        (fun x =>
          (1 : ℝ) *
            (∫ t in Ioo (0 : ℝ) (f x),
              t ^ (1/2 : ℝ))) μ := by

    exact (hfi.const_mul (2/3 : ℝ)).congr
      (Eventually.of_forall
        fun x => (he x).symm)

  obtain ⟨hi, heq⟩ :=
    direct_weighted_tail_tonelli
      μ f (fun _ => (1 : ℝ))
      hfm measurable_const hf₀
      (fun _ => zero_le_one)
      (b := (1/2 : ℝ))
      (by norm_num) hm

  have hmass (t : ℝ) :
      (∫ x in {x | t < f x},
        (1 : ℝ) ∂μ) =
          directDistribution μ f t := by

    unfold directDistribution
    rw [setIntegral_const, smul_eq_mul, mul_one]

  have hi' :
      IntegrableOn
        (fun t : ℝ =>
          t ^ (1/2 : ℝ) *
            directDistribution μ f t)
        (Ioi 0) volume := by

    simpa only [hmass] using hi

  refine ⟨hi', ?_⟩

  calc
    _ =
        ∫ t in Ioi (0 : ℝ),
          t ^ (1/2 : ℝ) *
            (∫ x in {x | t < f x},
              (1 : ℝ) ∂μ) := by

      simp_rw [hmass]

    _ =
        ∫ x,
          (1 : ℝ) *
            (∫ t in Ioo (0 : ℝ) (f x),
              t ^ (1/2 : ℝ)) ∂μ :=
      heq

    _ =
        ∫ x,
          (2/3 : ℝ) * (f x) ^ (3/2 : ℝ)
          ∂μ := by

      apply integral_congr_ae
      exact Eventually.of_forall he

    _ = _ := integral_const_mul _ _


/-- The integrated high-part mass identity
    needed for weak-(1,1) interpolation. -/
theorem direct_high_three_halves
    (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ)
    (hfm : Measurable f)
    (hf₀ : ∀ x, 0 ≤ f x)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hf : ∀ x, f x ≤ M) :

    IntegrableOn
      (fun t : ℝ =>
        t ^ (-1/2 : ℝ) *
          (∫ x in {x | t < f x},
            f x ∂μ))
      (Ioi 0) volume ∧

    (∫ t in Ioi (0 : ℝ),
      t ^ (-1/2 : ℝ) *
        (∫ x in {x | t < f x},
          f x ∂μ)) =

      2 * (∫ x, (f x) ^ (3/2 : ℝ) ∂μ) := by

  have hfi :=
    direct_three_halves_integrable
      μ f hfm hf₀ hM hf

  have he (x : X) :
      f x *
        (∫ t in Ioo (0 : ℝ) (f x),
          t ^ (-1/2 : ℝ)) =
        2 * (f x) ^ (3/2 : ℝ) := by

    rw [direct_head_negative_half_open (hf₀ x)]

    exact direct_high_moment_algebra (hf₀ x)

  have hm :
      Integrable
        (fun x =>
          f x *
            (∫ t in Ioo (0 : ℝ) (f x),
              t ^ (-1/2 : ℝ))) μ := by

    exact (hfi.const_mul 2).congr
      (Eventually.of_forall
        fun x => (he x).symm)

  obtain ⟨hi, heq⟩ :=
    direct_weighted_tail_tonelli
      μ f f hfm hfm hf₀ hf₀
      (b := (-1/2 : ℝ))
      (by norm_num) hm

  refine ⟨hi, ?_⟩

  calc
    _ =
        ∫ x,
          f x *
            (∫ t in Ioo (0 : ℝ) (f x),
              t ^ (-1/2 : ℝ)) ∂μ :=
      heq

    _ = ∫ x, 2 * (f x) ^ (3/2 : ℝ) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall he

    _ = _ := integral_const_mul _ _

end PowerMoments


section ScaledMoments

variable {X : Type*} [MeasurableSpace X]

/-- Scaling the three-halves power of a
    nonnegative real number. -/
theorem direct_three_halves_scale
    {a : ℝ} (ha : 0 ≤ a) :
    (a / 2) ^ (3/2 : ℝ) =
      a ^ (3/2 : ℝ) /
        (2 : ℝ) ^ (3/2 : ℝ) := by
  exact Real.div_rpow ha (by norm_num) (3/2 : ℝ)
/-- Distribution identity with the level 2t.

    This will be applied to |Tf|. -/
theorem direct_scaled_three_halves
    (μ : Measure X) [IsFiniteMeasure μ]
    (g : X → ℝ)
    (hgm : Measurable g)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hg : ∀ x, |g x| ≤ M) :

    IntegrableOn
      (fun t : ℝ =>
        t ^ (1/2 : ℝ) *
          μ.real {x | 2*t < |g x|})
      (Ioi 0) volume ∧

    (∫ t in Ioi (0 : ℝ),
      t ^ (1/2 : ℝ) *
        μ.real {x | 2*t < |g x|}) =

      ((2/3 : ℝ) /
        (2 : ℝ) ^ (3/2 : ℝ)) *
          (∫ x, |g x| ^ (3/2 : ℝ) ∂μ) := by

  let f : X → ℝ :=
    fun x => |g x| / 2

  have hfm : Measurable f :=
    hgm.abs.div measurable_const

  have hf₀ (x : X) : 0 ≤ f x := by
    dsimp [f]
    positivity

  have hf (x : X) : f x ≤ M/2 := by
    dsimp [f]
    exact div_le_div_of_nonneg_right
      (hg x) (by norm_num)

  obtain ⟨hi, heq⟩ :=
    direct_distribution_three_halves
      μ f hfm hf₀
      (show 0 ≤ M/2 by positivity) hf

  have htail (t : ℝ) :
      directDistribution μ f t =
        μ.real {x | 2*t < |g x|} := by

    unfold directDistribution

    congr 1

    ext x

    change t < |g x| / 2 ↔
      2*t < |g x|

    constructor <;> intro h <;> linarith

  have hi' :
      IntegrableOn
        (fun t : ℝ =>
          t ^ (1/2 : ℝ) *
            μ.real {x | 2*t < |g x|})
        (Ioi 0) volume := by

    simpa only [htail] using hi

  refine ⟨hi', ?_⟩

  have hpow (x : X) :
      (f x) ^ (3/2 : ℝ) =
        (1 / (2 : ℝ) ^ (3/2 : ℝ)) *
          |g x| ^ (3/2 : ℝ) := by

    change
      (|g x| / 2) ^ (3/2 : ℝ) = _

    rw [direct_three_halves_scale
      (abs_nonneg (g x))]

    ring

  calc
    _ =
        ∫ t in Ioi (0 : ℝ),
          t ^ (1/2 : ℝ) *
            directDistribution μ f t := by

      simp_rw [htail]

    _ = (2/3 : ℝ) *
        (∫ x, (f x) ^ (3/2 : ℝ) ∂μ) :=
      heq

    _ = _ := by
      simp_rw [hpow]
      rw [integral_const_mul]
      ring

end ScaledMoments

end Mazya60.Direct

#print axioms Mazya60.Direct.direct_head_positive_half
#print axioms Mazya60.Direct.direct_weighted_tail_tonelli
#print axioms Mazya60.Direct.direct_three_halves_integrable
#print axioms Mazya60.Direct.direct_distribution_three_halves
#print axioms Mazya60.Direct.direct_high_three_halves
#print axioms Mazya60.Direct.direct_scaled_three_halves
