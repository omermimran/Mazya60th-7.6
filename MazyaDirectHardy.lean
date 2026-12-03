
import Mathlib
import MazyaDirectInterpolation
import MazyaDirectInterpolationInput
import MazyaDirectInterpolationSplit

open Set Metric MeasureTheory Filter
open scoped ENNReal BigOperators Topology

noncomputable section

namespace Mazya60.Direct

section PowerWeights

/-- Integrability of a real power on a bounded
    interval with positive endpoint. -/
theorem direct_power_integrable
    {t b : ℝ}
    (ht : 0 < t)
    (hb : -1 < b) :
    IntegrableOn
      (fun s : ℝ => s ^ b)
      (Ioc 0 t) volume := by
  have hi :
      IntervalIntegrable
        (fun s : ℝ => s ^ b)
        volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' hb
  exact
    (intervalIntegrable_iff_integrableOn_Ioc_of_le
      ht.le).mp hi

/-- Reuse the previously verified head integral
    in its set-integral form. -/
theorem direct_head_quarter_set
    {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioc (0 : ℝ) t,
      s ^ (-3/4 : ℝ)) =
        4 * t ^ (1/4 : ℝ) := by
  rw [← intervalIntegral.integral_of_le ht.le]
  exact interp_head_quarter ht


theorem direct_head_half_set
    {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioc (0 : ℝ) t,
      s ^ (-1/2 : ℝ)) =
        2 * t ^ (1/2 : ℝ) := by
  rw [← intervalIntegral.integral_of_le ht.le]
  exact interp_head_half ht


/-- The two factors used in weighted
    Cauchy-Schwarz multiply to sqrt D. -/
theorem direct_hardy_factor
    {s D : ℝ}
    (hs : 0 < s)
    (hD : 0 ≤ D) :
    (s ^ (-3/8 : ℝ)) *
      (s ^ (3/8 : ℝ) * Real.sqrt D) =
        Real.sqrt D := by
  calc
    _ =
        (s ^ (-3/8 : ℝ) *
          s ^ (3/8 : ℝ)) *
          Real.sqrt D := by ring
    _ = _ := by
      rw [← Real.rpow_add hs]
      norm_num


/-- Square of the first Hardy factor. -/
theorem direct_hardy_factor_left_sq
    {s : ℝ}
    (hs : 0 < s) :
    (s ^ (-3/8 : ℝ))^2 =
      s ^ (-3/4 : ℝ) := by
  rw [pow_two, ← Real.rpow_add hs]
  norm_num


/-- Square of the second Hardy factor. -/
theorem direct_hardy_factor_right_sq
    {s D : ℝ}
    (hs : 0 < s)
    (hD : 0 ≤ D) :
    (s ^ (3/8 : ℝ) * Real.sqrt D)^2 =
      s ^ (3/4 : ℝ) * D := by
  rw [mul_pow, Real.sq_sqrt hD]
  rw [pow_two, ← Real.rpow_add hs]
  norm_num

end PowerWeights


section IntegralCauchySchwarz

variable {X : Type*} [MeasurableSpace X]

/-- An elementary real integral Cauchy-Schwarz
    inequality proved from positivity of squares.

    The integrability of u², v² and uv is
    explicit. This avoids dependence on
    the particular Lp Hölder API. -/
theorem direct_integral_cauchy_sq
    (μ : Measure X)
    (u v : X → ℝ)
    (hu : Integrable (fun x => (u x)^2) μ)
    (hv : Integrable (fun x => (v x)^2) μ)
    (huv : Integrable (fun x => u x * v x) μ) :
    (∫ x, u x * v x ∂μ)^2 ≤
      (∫ x, (u x)^2 ∂μ) *
        (∫ x, (v x)^2 ∂μ) := by

  let A : ℝ := ∫ x, (u x)^2 ∂μ
  let B : ℝ := ∫ x, u x * v x ∂μ
  let C : ℝ := ∫ x, (v x)^2 ∂μ

  have hA : 0 ≤ A :=
    integral_nonneg fun x => sq_nonneg _

  have hC : 0 ≤ C :=
    integral_nonneg fun x => sq_nonneg _

  have hquad (a : ℝ) :
      0 ≤ A - 2 * a * B + a^2 * C := by

    have he (x : X) :
        (u x - a * v x)^2 =
          ((u x)^2 - (2*a) * (u x * v x)) +
            a^2 * (v x)^2 := by
      ring

    have hi₁ :
        Integrable
          (fun x =>
            (u x)^2 - (2*a) * (u x * v x))
          μ :=
      hu.sub (huv.const_mul (2*a))

    have hi₂ :
        Integrable
          (fun x => a^2 * (v x)^2)
          μ :=
      hv.const_mul (a^2)

    calc
      0 ≤ ∫ x, (u x - a * v x)^2 ∂μ :=
        integral_nonneg fun x => sq_nonneg _
      _ =
          ∫ x,
            ((u x)^2 -
              (2*a) * (u x * v x)) +
              a^2 * (v x)^2 ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall he
      _ = A - 2*a*B + a^2*C := by
        rw [integral_add hi₁ hi₂,
          integral_sub hu
            (huv.const_mul (2*a)),
          integral_const_mul,
          integral_const_mul]

  change B^2 ≤ A*C

  by_cases hc : C = 0

  · have hb : B = 0 := by
      by_contra hn
      have h :=
        hquad ((A+1)/(2*B))
      rw [hc, mul_zero, add_zero] at h
      have he :
          2 * ((A+1)/(2*B)) * B =
            A+1 := by
        field_simp [hn] <;> ring
      rw [he] at h
      linarith
    rw [hb, hc]
    norm_num

  · have hc' : 0 < C :=
      lt_of_le_of_ne hC (Ne.symm hc)

    have h := hquad (B/C)

    have he :
        A - 2*(B/C)*B + (B/C)^2*C =
          A - B^2/C := by
      field_simp [hc] <;> ring

    rw [he] at h

    have hh : B^2/C ≤ A := by
      linarith

    exact (div_le_iff₀ hc').mp hh

end IntegralCauchySchwarz


section Hardy

/-- The pointwise weighted Hardy estimate
    for a bounded nonnegative measurable
    distribution function.

    No operator boundedness is assumed. -/
theorem direct_hardy_pointwise
    (D : ℝ → ℝ)
    (hDm : Measurable D)
    (hD₀ : ∀ s, 0 ≤ D s)
    {L : ℝ}
    (hL : 0 ≤ L)
    (hD : ∀ s, D s ≤ L)
    {t : ℝ}
    (ht : 0 < t) :

    (∫ s in Ioc (0 : ℝ) t,
      Real.sqrt (D s))^2 ≤

      4 * t ^ (1/4 : ℝ) *
        (∫ s in Ioc (0 : ℝ) t,
          s ^ (3/4 : ℝ) * D s) := by

  let ν : Measure ℝ :=
    volume.restrict (Ioc 0 t)

  let u : ℝ → ℝ :=
    fun s => s ^ (-3/8 : ℝ)

  let v : ℝ → ℝ :=
    fun s =>
      s ^ (3/8 : ℝ) * Real.sqrt (D s)

  have hmeas :
      MeasurableSet (Ioc (0 : ℝ) t) :=
    measurableSet_Ioc

  letI : IsFiniteMeasure ν := ⟨by
    change
      volume.restrict (Ioc (0 : ℝ) t)
        univ < ⊤
    rw [Measure.restrict_apply_univ]
    simp [Real.volume_Ioc]⟩

  have hae :
      ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) t :=
    ae_restrict_mem hmeas

  have hu_eq :
      (fun s => (u s)^2) =ᵐ[ν]
        (fun s => s ^ (-3/4 : ℝ)) := by
    filter_upwards [hae] with s hs
    exact direct_hardy_factor_left_sq hs.1

  have hv_eq :
      (fun s => (v s)^2) =ᵐ[ν]
        (fun s => s ^ (3/4 : ℝ) * D s) := by
    filter_upwards [hae] with s hs
    exact direct_hardy_factor_right_sq
      hs.1 (hD₀ s)

  have huv_eq :
      (fun s => u s * v s) =ᵐ[ν]
        (fun s => Real.sqrt (D s)) := by
    filter_upwards [hae] with s hs
    exact direct_hardy_factor hs.1 (hD₀ s)

  have hu_major :
      Integrable
        (fun s : ℝ => s ^ (-3/4 : ℝ))
        ν :=
    direct_power_integrable ht
      (by norm_num : -1 < (-3/4 : ℝ))

  have hu :
      Integrable (fun s => (u s)^2) ν :=
    hu_major.congr hu_eq.symm

  have hpow :
      Integrable
        (fun s : ℝ => s ^ (3/4 : ℝ))
        ν :=
    direct_power_integrable ht
      (by norm_num : -1 < (3/4 : ℝ))

  have hpm :
      Measurable
        (fun s : ℝ => s ^ (3/4 : ℝ)) := by
    fun_prop

  have hv_major :
      Integrable
        (fun s => s ^ (3/4 : ℝ) * D s)
        ν := by
    refine (hpow.const_mul L).mono'
      (hpm.mul hDm).aestronglyMeasurable ?_

    filter_upwards [hae] with s hs

    change
      ‖s ^ (3/4 : ℝ) * D s‖ ≤
        L * s ^ (3/4 : ℝ)

    have hp :
        0 ≤ s ^ (3/4 : ℝ) :=
      Real.rpow_nonneg hs.1.le _

    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hp (hD₀ s))]

    calc
      _ ≤ s ^ (3/4 : ℝ) * L :=
        mul_le_mul_of_nonneg_left (hD s) hp
      _ = _ := mul_comm _ _

  have hv :
      Integrable (fun s => (v s)^2) ν :=
    hv_major.congr hv_eq.symm

  have hsqrt :
      Integrable
        (fun s => Real.sqrt (D s)) ν := by
    refine
      (integrable_const (Real.sqrt L)).mono'
        (Real.continuous_sqrt.measurable.comp
          hDm).aestronglyMeasurable ?_

    apply Eventually.of_forall
    intro s

    rw [Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]

    exact Real.sqrt_le_sqrt (hD s)

  have huv :
      Integrable (fun s => u s * v s) ν :=
    hsqrt.congr huv_eq.symm

  have hcs :=
    direct_integral_cauchy_sq ν u v
      hu hv huv

  have he₁ :
      (∫ s, (u s)^2 ∂ν) =
        ∫ s, s ^ (-3/4 : ℝ) ∂ν :=
    integral_congr_ae hu_eq

  have he₂ :
      (∫ s, (v s)^2 ∂ν) =
        ∫ s, s ^ (3/4 : ℝ) * D s ∂ν :=
    integral_congr_ae hv_eq

  have he₃ :
      (∫ s, u s * v s ∂ν) =
        ∫ s, Real.sqrt (D s) ∂ν :=
    integral_congr_ae huv_eq

  rw [he₁, he₂, he₃] at hcs

  have hweight :
      (∫ s, s ^ (-3/4 : ℝ) ∂ν) =
        4 * t ^ (1/4 : ℝ) :=
    direct_head_quarter_set ht

  rw [hweight] at hcs

  exact hcs

end Hardy


section DistributionHardy

variable {X : Type*} [MeasurableSpace X]

/-- Real-valued distribution function. -/
def directDistribution
    (μ : Measure X)
    (f : X → ℝ)
    (s : ℝ) : ℝ :=
  μ.real {x | s < f x}


theorem directDistribution_nonneg
    (μ : Measure X)
    (f : X → ℝ)
    (s : ℝ) :
    0 ≤ directDistribution μ f s :=
  ENNReal.toReal_nonneg


theorem directDistribution_le_total
    (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ)
    (s : ℝ) :
    directDistribution μ f s ≤
      μ.real univ := by
  unfold directDistribution
  exact ENNReal.toReal_mono
    (measure_ne_top μ _)
    (measure_mono (subset_univ _))


theorem directDistribution_antitone
    (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) :
    Antitone (directDistribution μ f) := by
  intro s t hst
  unfold directDistribution
  apply ENNReal.toReal_mono
    (measure_ne_top μ _)
  apply measure_mono
  intro x hx
  change t < f x at hx
  change s < f x
  exact hst.trans_lt hx


theorem directDistribution_measurable
    (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) :
    Measurable (directDistribution μ f) :=
  (directDistribution_antitone μ f).measurable


/-- Apply the abstract Hardy estimate to
    the actual distribution function. -/
theorem direct_distribution_hardy
    (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ)
    {t : ℝ}
    (ht : 0 < t) :

    (∫ s in Ioc (0 : ℝ) t,
      Real.sqrt (μ.real {x | s < f x}))^2 ≤

      4 * t ^ (1/4 : ℝ) *
        (∫ s in Ioc (0 : ℝ) t,
          s ^ (3/4 : ℝ) *
            μ.real {x | s < f x}) := by

  exact
    direct_hardy_pointwise
      (directDistribution μ f)
      (directDistribution_measurable μ f)
      (directDistribution_nonneg μ f)
      (L := μ.real univ)
      ENNReal.toReal_nonneg
      (directDistribution_le_total μ f)
      ht

end DistributionHardy

end Mazya60.Direct

#print axioms Mazya60.Direct.direct_power_integrable
#print axioms Mazya60.Direct.direct_integral_cauchy_sq
#print axioms Mazya60.Direct.direct_hardy_pointwise
#print axioms Mazya60.Direct.direct_distribution_hardy
