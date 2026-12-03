
import Mathlib
import MazyaDirectDuality
import MazyaDirectPowerMoments

open Set Metric MeasureTheory Filter
open scoped ENNReal BigOperators Topology

noncomputable section

namespace Mazya60.Direct

section SquareMoments

variable {X : Type*}
  [MetricSpace X]
  [SecondCountableTopology X]
  [MeasurableSpace X]
  [BorelSpace X]


/-- Integrability of the square of a bounded
    measurable function. -/
theorem direct_square_integrable
    (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ)
    (hfm : Measurable f)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hf : ∀ x, |f x| ≤ M) :
    Integrable (fun x => |f x|^2) μ := by

  have hi :=
    direct_bounded_mul_integrable
      μ (fun x => |f x|)
      (fun x => |f x|)
      hfm.abs hfm.abs hM hM
      (fun x => by
        simpa only [abs_abs] using hf x)
      (fun x => by
        simpa only [abs_abs] using hf x)

  simpa only [pow_two] using hi


/-- The improper integral required for the
    low-amplitude cubic moment. -/
theorem direct_tail_minus_two
    {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi a, t ^ (-2 : ℝ)) =
      a⁻¹ := by

  rw [integral_Ioi_rpow_of_lt
    (by norm_num : (-2 : ℝ) < -1) ha]

  norm_num [Real.rpow_neg_one]


/-- Cancellation of the cubic weight against
    the improper integral. -/
theorem direct_low_cube_scalar
    {a : ℝ} (ha : 0 < a) :
    a^3 *
      (∫ t in Ioi a, t ^ (-2 : ℝ)) =
        a^2 := by

  rw [direct_tail_minus_two ha]

  field_simp [ne_of_gt ha]


/-- Integral of the identity function over
    an initial positive interval. -/
theorem direct_head_one_open
    {a : ℝ} (ha : 0 ≤ a) :
    (∫ t in Ioo (0 : ℝ) a, t) =
      a^2 / 2 := by

  rw [direct_integral_Ioo_eq_Ioc]

  rw [← intervalIntegral.integral_of_le ha]

  rw [integral_id]

  ring


/-- The low-amplitude cubic moment.

    Product integrability is proved explicitly,
    including the case where f vanishes. -/
theorem direct_low_cube_moment
    (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ)
    (hfm : Measurable f)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hf : ∀ x, |f x| ≤ M) :

    IntegrableOn
      (fun t : ℝ =>
        t ^ (-2 : ℝ) *
          (∫ x in {x | |f x| < t},
            |f x|^3 ∂μ))
      (Ioi 0) volume
    ∧
    (∫ t in Ioi (0 : ℝ),
      t ^ (-2 : ℝ) *
        (∫ x in {x | |f x| < t},
          |f x|^3 ∂μ)) =
      ∫ x, |f x|^2 ∂μ := by

  let ν : Measure ℝ :=
    volume.restrict (Ioi 0)

  let E : Set (X × ℝ) :=
    {p | |f p.1| < p.2}

  let H : X × ℝ → ℝ :=
    E.indicator
      (fun p =>
        |f p.1|^3 * p.2 ^ (-2 : ℝ))

  have hE : MeasurableSet E := by

    exact measurableSet_lt
      (hfm.abs.comp measurable_fst)
      measurable_snd

  have hHm : Measurable H := by

    apply Measurable.indicator _ hE

    fun_prop

  have hH₀ (p : X × ℝ) :
      0 ≤ H p := by

    by_cases hp : p ∈ E

    · dsimp only [H]; rw [indicator_of_mem hp]

      exact mul_nonneg
        (pow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg
          (le_trans
            (abs_nonneg (f p.1))
            (le_of_lt
              (show |f p.1| < p.2 from hp)))
          _)

    · dsimp only [H]; rw [indicator_of_notMem hp]


  /- Identify each section of the
     product integrand. -/

  have hrowfun (x : X) :
      (fun t => H (x,t)) =
        (Ioi (|f x|)).indicator
          (fun t =>
            |f x|^3 *
              t ^ (-2 : ℝ)) := by

    funext t

    by_cases ht : |f x| < t

    · have he : (x,t) ∈ E := ht

      dsimp only [H]; rw [indicator_of_mem he,
        indicator_of_mem ht]

    · have he : (x,t) ∉ E := ht

      dsimp only [H]; rw [indicator_of_notMem he,
        indicator_of_notMem ht]


  have hrestrict (x : X) :
      ν.restrict (Ioi (|f x|)) =
        volume.restrict (Ioi (|f x|)) := by

    change
      (volume.restrict (Ioi (0 : ℝ))).restrict
        (Ioi (|f x|)) =
          volume.restrict (Ioi (|f x|))

    apply Measure.restrict_restrict_of_subset

    intro t ht

    exact lt_of_le_of_lt
      (abs_nonneg (f x)) ht


  /- Establish integrability of every row,
     separately handling f x = 0. -/

  have hrow (x : X) :
      Integrable (fun t => H (x,t)) ν := by

    by_cases hx : |f x| = 0

    · rw [hrowfun]

      simp [hx]

    · have hx' : 0 < |f x| :=
        lt_of_le_of_ne
          (abs_nonneg _) (Ne.symm hx)

      rw [hrowfun,
        integrable_indicator_iff measurableSet_Ioi]

      change Integrable
        (fun t : ℝ =>
          |f x|^3 * t ^ (-2 : ℝ))
        (ν.restrict (Ioi (|f x|)))

      rw [hrestrict]

      exact
        (integrableOn_Ioi_rpow_of_lt
          (by norm_num : (-2 : ℝ) < -1)
          hx').const_mul (|f x|^3)


  /- Evaluate each row integral. -/

  have hrowval (x : X) :
      (∫ t, H (x,t) ∂ν) =
        |f x|^2 := by

    by_cases hx : |f x| = 0

    · rw [hrowfun]

      simp [hx]

    · have hx' : 0 < |f x| :=
        lt_of_le_of_ne
          (abs_nonneg _) (Ne.symm hx)

      rw [hrowfun,
        integral_indicator measurableSet_Ioi]

      change
        (∫ t,
          |f x|^3 * t ^ (-2 : ℝ)
          ∂(ν.restrict (Ioi (|f x|)))) =
            |f x|^2

      rw [hrestrict, integral_const_mul]

      exact direct_low_cube_scalar hx'


  /- The integral of the norm of each row
     is the square of f. -/

  have hnormval :
      (fun x =>
        ∫ t, ‖H (x,t)‖ ∂ν) =
          fun x => |f x|^2 := by

    funext x

    calc
      _ = ∫ t, H (x,t) ∂ν := by

        apply integral_congr_ae

        apply Eventually.of_forall

        intro t

        change ‖H (x,t)‖ = H (x,t)
        rw [Real.norm_eq_abs,
          abs_of_nonneg (hH₀ (x,t))]

      _ = _ := hrowval x


  have hnormi :
      Integrable
        (fun x =>
          ∫ t, ‖H (x,t)‖ ∂ν) μ := by

    rw [hnormval]

    exact direct_square_integrable
      μ f hfm hM hf


  have hprod :
      Integrable H (μ.prod ν) :=
    (integrable_prod_iff
      hHm.aestronglyMeasurable).2
        ⟨Eventually.of_forall hrow,
          hnormi⟩


  /- Identify the other sections. -/

  have hcolval (t : ℝ) :
      (∫ x, H (x,t) ∂μ) =
        t ^ (-2 : ℝ) *
          (∫ x in {x | |f x| < t},
            |f x|^3 ∂μ) := by

    have ht :
        MeasurableSet
          {x | |f x| < t} :=
      measurableSet_lt hfm.abs
        measurable_const

    have he :
        (fun x => H (x,t)) =
          ({x | |f x| < t} : Set X).indicator
            (fun x =>
              t ^ (-2 : ℝ) * |f x|^3) := by

      funext x

      by_cases hx : |f x| < t

      · have he' : (x,t) ∈ E := hx

        have hx' :
            x ∈ {x | |f x| < t} := hx

        dsimp only [H]; rw [indicator_of_mem he',
          indicator_of_mem hx']

        ring

      · have he' : (x,t) ∉ E := hx

        have hx' :
            x ∉ {x | |f x| < t} := hx

        dsimp only [H]; rw [indicator_of_notMem he',
          indicator_of_notMem hx']

    rw [he, integral_indicator ht,
      integral_const_mul]


  have hcolfun :
      (fun t => ∫ x, H (x,t) ∂μ) =
        fun t =>
          t ^ (-2 : ℝ) *
            (∫ x in {x | |f x| < t},
              |f x|^3 ∂μ) := by

    funext t
    exact hcolval t


  /- Fubini: both iterated integrals are
     now justified. -/

  constructor

  · change Integrable _ ν

    have hi := hprod.integral_prod_right

    rw [hcolfun] at hi

    exact hi

  · calc

      (∫ t in Ioi (0 : ℝ),
        t ^ (-2 : ℝ) *
          (∫ x in {x | |f x| < t},
            |f x|^3 ∂μ)) =
          ∫ t, ∫ x, H (x,t) ∂μ ∂ν := by

        change
          (∫ t,
            t ^ (-2 : ℝ) *
              (∫ x in {x | |f x| < t},
                |f x|^3 ∂μ) ∂ν) = _

        rw [hcolfun]

      _ = ∫ p, H p ∂(μ.prod ν) :=
        (integral_prod_symm H hprod).symm

      _ = ∫ x, ∫ t, H (x,t) ∂ν ∂μ :=
        integral_prod H hprod

      _ = _ := by

        apply integral_congr_ae

        exact Eventually.of_forall hrowval


/-- Square-moment layer cake at the scaled
    threshold 2t.

    The resulting coefficient is 1/8. -/
theorem direct_scaled_square_moment
    (μ : Measure X) [IsFiniteMeasure μ]
    (g : X → ℝ)
    (hgm : Measurable g)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hg : ∀ x, |g x| ≤ M) :

    IntegrableOn
      (fun t : ℝ =>
        t * μ.real
          {x | 2*t < |g x|})
      (Ioi 0) volume
    ∧
    (∫ t in Ioi (0 : ℝ),
      t * μ.real
        {x | 2*t < |g x|}) =
      (1/8 : ℝ) *
        (∫ x, |g x|^2 ∂μ) := by

  let a : X → ℝ :=
    fun x => |g x| / 2

  have ham : Measurable a := by

    exact hgm.abs.div_const 2

  have ha₀ (x : X) :
      0 ≤ a x := by

    exact div_nonneg (abs_nonneg _) (by norm_num)


  have hmoment_eq (x : X) :
      (1 : ℝ) *
        (∫ t in Ioo (0 : ℝ) (a x),
          t ^ (1 : ℝ)) =
          (1/8 : ℝ) * |g x|^2 := by

    simp only [Real.rpow_one, one_mul]

    rw [direct_head_one_open (ha₀ x)]

    change
      (|g x| / 2)^2 / 2 =
        (1/8 : ℝ) * |g x|^2

    ring


  have hmoment_fun :
      (fun x =>
        (1 : ℝ) *
          (∫ t in Ioo (0 : ℝ) (a x),
            t ^ (1 : ℝ))) =
        fun x =>
          (1/8 : ℝ) * |g x|^2 := by

    funext x

    exact hmoment_eq x


  have hmoment :
      Integrable
        (fun x =>
          (1 : ℝ) *
            (∫ t in Ioo (0 : ℝ) (a x),
              t ^ (1 : ℝ))) μ := by

    rw [hmoment_fun]

    exact
      (direct_square_integrable
        μ g hgm hM hg).const_mul (1/8 : ℝ)


  have hh :=
    direct_weighted_tail_tonelli
      μ a (fun _ => (1 : ℝ))
      ham measurable_const ha₀
      (fun _ => by norm_num)
      (by norm_num : (-1 : ℝ) < 1)
      hmoment


  have hset (t : ℝ) :
      {x | t < a x} =
        {x | 2*t < |g x|} := by

    ext x

    change
      t < |g x| / 2 ↔
        2*t < |g x|

    constructor <;> intro hx <;> linarith


  have hinner (t : ℝ) :
      (∫ x in {x | t < a x},
        (1 : ℝ) ∂μ) =
          μ.real {x | 2*t < |g x|} := by

    rw [hset]

    simp [Measure.real]


  have hfun :
      (fun t : ℝ =>
        t ^ (1 : ℝ) *
          (∫ x in {x | t < a x},
            (1 : ℝ) ∂μ)) =
        fun t =>
          t * μ.real
            {x | 2*t < |g x|} := by

    funext t

    rw [Real.rpow_one, hinner]


  constructor

  · have hi := hh.1

    rw [hfun] at hi

    exact hi

  · have he := hh.2

    rw [hfun, hmoment_fun,
      integral_const_mul] at he

    exact he


end SquareMoments

end Mazya60.Direct

#print axioms Mazya60.Direct.direct_square_integrable
#print axioms Mazya60.Direct.direct_tail_minus_two
#print axioms Mazya60.Direct.direct_low_cube_scalar
#print axioms Mazya60.Direct.direct_head_one_open
#print axioms Mazya60.Direct.direct_low_cube_moment
#print axioms Mazya60.Direct.direct_scaled_square_moment
