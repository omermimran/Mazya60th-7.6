
import Mathlib
import MazyaDirectInterpolationInput
import MazyaDirectInterpolationSplit
import MazyaDirectHardy
import MazyaDirectHardyIntegral
import MazyaDirectPowerMoments

open Set Metric MeasureTheory Filter
open scoped ENNReal BigOperators Topology

noncomputable section

namespace Mazya60.Direct

section StrongThreeHalves

variable {X : Type*}
  [MetricSpace X]
  [SecondCountableTopology X]
  [MeasurableSpace X]
  [BorelSpace X]

/-- The positive-input three-halves moment constant. -/
def directThreeHalvesConstant
    (A J : ℝ) : ℝ :=
  (2 : ℝ) ^ (3/2 : ℝ) *
    (3*A + 64*J^2)


theorem directThreeHalvesConstant_nonneg
    {A J : ℝ}
    (hA : 0 ≤ A) :
    0 ≤ directThreeHalvesConstant A J := by
  unfold directThreeHalvesConstant
  positivity


/-- Multiplying the weak-(1,1) contribution
    by the layer-cake weight. -/
theorem direct_three_halves_weight_one
    {t : ℝ} (ht : 0 < t)
    (A m : ℝ) :
    t ^ (1/2 : ℝ) * (A / t * m) =
      A * (t ^ (-1/2 : ℝ) * m) := by

  have he :
      t ^ (1/2 : ℝ) / t =
        t ^ (-1/2 : ℝ) := by
    calc
      _ = t ^ (1/2 : ℝ) /
          t ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_sub ht]
        norm_num

  calc
    _ = A *
        ((t ^ (1/2 : ℝ) / t) * m) := by
      ring
    _ = _ := by rw [he]


/-- Multiplying the Lorentz contribution by
    the layer-cake weight. -/
theorem direct_three_halves_weight_two
    {t : ℝ} (ht : 0 < t)
    (J L : ℝ) :
    t ^ (1/2 : ℝ) *
      ((2*J)^2 / t^2 * L^2) =
        (2*J)^2 *
          (t ^ (-3/2 : ℝ) * L^2) := by

  have he :
      t ^ (1/2 : ℝ) / t^2 =
        t ^ (-3/2 : ℝ) := by
    calc
      _ = t ^ (1/2 : ℝ) /
          t ^ (2 : ℝ) := by
        rw [Real.rpow_two]
      _ = _ := by
        rw [← Real.rpow_sub ht]
        norm_num

  calc
    _ = (2*J)^2 *
        ((t ^ (1/2 : ℝ) / t^2) *
          L^2) := by ring
    _ = _ := by rw [he]


/-- Strong three-halves boundedness for
    nonnegative bounded measurable inputs.

    The endpoint assumptions are weak type (1,1)
    and the Lorentz weak-L² estimate.

    The preliminary row bound B is used only
    to justify output integrability. It does not
    enter the final constant. -/
theorem direct_strong_three_halves_nonnegative
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hrow : ∀ x, Integrable (K x) μ)
    {B A J : ℝ}
    (hB : 0 ≤ B)
    (hA : 0 ≤ A)
    (hJ : 0 ≤ J)
    (hbound : ∀ x,
      (∫ y, |K x y| ∂μ) ≤ B)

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
    (hf : ∀ x, f x ≤ M) :

    (∫ x,
      |directApply μ K f x| ^
        (3/2 : ℝ) ∂μ) ≤

      directThreeHalvesConstant A J *
        (∫ x, (f x) ^ (3/2 : ℝ) ∂μ) := by

  let T := directApply μ K f

  let F : ℝ :=
    ∫ x, (f x) ^ (3/2 : ℝ) ∂μ

  let ν : Measure ℝ :=
    volume.restrict (Ioi 0)

  let P : ℝ → ℝ :=
    fun t =>
      t ^ (-1/2 : ℝ) *
        (∫ x in {x | t < f x},
          f x ∂μ)

  let Q : ℝ → ℝ :=
    fun t =>
      t ^ (-3/2 : ℝ) *
        (∫ s in Ioc (0 : ℝ) t,
          Real.sqrt
            (μ.real {x | s < f x}))^2

  let R : ℝ → ℝ :=
    fun t =>
      t ^ (1/2 : ℝ) *
        μ.real {x | 2*t < |T x|}

  have hF : 0 ≤ F := by
    exact integral_nonneg
      (fun x =>
        Real.rpow_nonneg (hf₀ x) _)

  have hbf (x : X) :
      |f x| ≤ M := by
    rw [abs_of_nonneg (hf₀ x)]
    exact hf x

  have hTm : Measurable T :=
    directApply_measurable
      μ K hK f hfm

  have hTb (x : X) :
      |T x| ≤ M * B :=
    directApply_pointwise_bound
      μ K hK hrow hB hbound
      f hfm hM hbf x

  /- Input distribution moment. -/

  obtain ⟨hDi, hDeq⟩ :=
    direct_distribution_three_halves
      μ f hfm hf₀ hM hf

  /- High-part mass identity. -/

  obtain ⟨hPi, hPeq⟩ :=
    direct_high_three_halves
      μ f hfm hf₀ hM hf

  have hPi' : Integrable P ν := hPi

  have hPeq' :
      (∫ t, P t ∂ν) = 2 * F :=
    hPeq

  /- Integrated Hardy inequality. -/

  obtain ⟨hQi, hQbound⟩ :=
    direct_hardy_integrated
      (directDistribution μ f)
      (directDistribution_measurable μ f)
      (directDistribution_nonneg μ f)
      (L := μ.real univ)
      ENNReal.toReal_nonneg
      (directDistribution_le_total μ f)
      hDi

  have hQi' : Integrable Q ν := hQi

  have hQbound' :
      (∫ t, Q t ∂ν) ≤
        (32/3 : ℝ) * F := by

    calc
      _ ≤
          16 *
            (∫ s in Ioi (0 : ℝ),
              s ^ (1/2 : ℝ) *
                directDistribution μ f s) :=
        hQbound

      _ = _ := by
        rw [hDeq]
        change 16 * ((2/3 : ℝ) * F) =
          (32/3 : ℝ) * F
        ring

  /- The output distribution moment.
     Preliminary boundedness ensures
     the required integrability. -/

  obtain ⟨hRi, hReq⟩ :=
    direct_scaled_three_halves
      μ T hTm
      (show 0 ≤ M*B by positivity)
      hTb

  have hRi' : Integrable R ν := hRi

  have hReq' :
      (∫ t, R t ∂ν) =
        ((2/3 : ℝ) /
          (2 : ℝ) ^ (3/2 : ℝ)) *
            (∫ x, |T x| ^
              (3/2 : ℝ) ∂μ) :=
    hReq

  /- The pointwise weighted distribution
     inequality. -/

  have hpoint
      (t : ℝ) (ht : 0 < t) :
      R t ≤ A * P t + (2*J)^2 * Q t := by

    have hd :=
      direct_interpolation_distribution
        μ K hK hrow hA hJ
        hweak hlorentz
        f hfm hf₀ hM hf ht

    let m : ℝ :=
      ∫ x in {x | t < f x}, f x ∂μ

    let L : ℝ :=
      ∫ s in Ioc (0 : ℝ) t,
        Real.sqrt
          (μ.real {x | s < f x})

    change
      μ.real {x | 2*t < |T x|} ≤
        A / t * m +
          (2*J)^2 / t^2 * L^2 at hd

    change
      t ^ (1/2 : ℝ) *
        μ.real {x | 2*t < |T x|} ≤
        A * (t ^ (-1/2 : ℝ) * m) +
          (2*J)^2 *
            (t ^ (-3/2 : ℝ) * L^2)

    calc
      _ ≤ t ^ (1/2 : ℝ) *
          (A / t * m +
            (2*J)^2 / t^2 * L^2) :=
        mul_le_mul_of_nonneg_left hd
          (Real.rpow_nonneg ht.le _)

      _ =
          t ^ (1/2 : ℝ) *
            (A / t * m) +
          t ^ (1/2 : ℝ) *
            ((2*J)^2 / t^2 * L^2) := by
        ring

      _ = _ := by
        rw [direct_three_halves_weight_one
              ht A m,
            direct_three_halves_weight_two
              ht J L]

  /- Integrate the distribution inequality. -/

  have hae :
      ∀ᵐ t ∂ν, 0 < t :=
    ae_restrict_mem measurableSet_Ioi

  have htotal :
      (∫ t, R t ∂ν) ≤
        A * (∫ t, P t ∂ν) +
          (2*J)^2 * (∫ t, Q t ∂ν) := by

    calc
      _ ≤
          ∫ t,
            A * P t + (2*J)^2 * Q t
            ∂ν := by

        apply integral_mono_ae hRi'
          ((hPi'.const_mul A).add
            (hQi'.const_mul ((2*J)^2)))

        filter_upwards [hae] with t ht

        exact hpoint t ht

      _ = _ := by
        rw [integral_add
          (hPi'.const_mul A)
          (hQi'.const_mul ((2*J)^2)),
          integral_const_mul,
          integral_const_mul]

  rw [hPeq'] at htotal

  have hfinal :
      (∫ t, R t ∂ν) ≤
        A * (2 * F) +
          (2*J)^2 * ((32/3 : ℝ) * F) :=
    htotal.trans
      (add_le_add
        (le_refl (A * (2 * F)))
        (mul_le_mul_of_nonneg_left
          hQbound' (sq_nonneg (2*J))))

  rw [hReq'] at hfinal

  let c : ℝ :=
    (2 : ℝ) ^ (3/2 : ℝ)

  have hc : 0 < c := by
    dsimp [c]
    positivity

  change
    ((2/3 : ℝ) / c) *
      (∫ x, |T x| ^
        (3/2 : ℝ) ∂μ) ≤
      A * (2 * F) +
        (2*J)^2 * ((32/3 : ℝ) * F)
    at hfinal

  have hmul :=
    mul_le_mul_of_nonneg_left
      hfinal (show 0 ≤ (3/2 : ℝ)*c by
        positivity)

  have he₁ :
      (3/2 : ℝ)*c *
        (((2/3 : ℝ)/c) *
          (∫ x, |T x| ^
            (3/2 : ℝ) ∂μ)) =
          (∫ x, |T x| ^
            (3/2 : ℝ) ∂μ) := by

    field_simp [ne_of_gt hc] <;> ring

  have he₂ :
      (3/2 : ℝ)*c *
        (A * (2 * F) +
          (2*J)^2 * ((32/3 : ℝ) * F)) =
        c * (3*A + 64*J^2) * F := by
    ring

  rw [he₁, he₂] at hmul

  exact hmul


/-- A convenient nonoptimal power inequality.

    We use the factor 4 rather than optimizing
    the constant 2^(1/2). -/
theorem direct_three_halves_add_bound
    {a b : ℝ}
    (ha : 0 ≤ a)
    (hb : 0 ≤ b) :

    (a+b) ^ (3/2 : ℝ) ≤
      4 * (a ^ (3/2 : ℝ) +
        b ^ (3/2 : ℝ)) := by

  have htwo :
      (2 : ℝ) ^ (3/2 : ℝ) ≤ 4 := by

    calc
      _ ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le
          (by norm_num) (by norm_num)

      _ = _ := by norm_num

  by_cases h : a ≤ b

  · have hh :
        (a+b) ^ (3/2 : ℝ) ≤
          (2*b) ^ (3/2 : ℝ) :=
      Real.rpow_le_rpow
        (add_nonneg ha hb)
        (by linarith) (by norm_num)

    calc
      _ ≤ _ := hh
      _ =
          (2 : ℝ) ^ (3/2 : ℝ) *
            b ^ (3/2 : ℝ) :=
        Real.mul_rpow (by norm_num) hb

      _ ≤ 4 * b ^ (3/2 : ℝ) :=
        mul_le_mul_of_nonneg_right
          htwo (Real.rpow_nonneg hb _)

      _ ≤ _ := by
        have hp := Real.rpow_nonneg ha (3/2 : ℝ)
        linarith

  · have h' : b ≤ a :=
      le_of_not_ge h

    have hh :
        (a+b) ^ (3/2 : ℝ) ≤
          (2*a) ^ (3/2 : ℝ) :=
      Real.rpow_le_rpow
        (add_nonneg ha hb)
        (by linarith) (by norm_num)

    calc
      _ ≤ _ := hh
      _ =
          (2 : ℝ) ^ (3/2 : ℝ) *
            a ^ (3/2 : ℝ) :=
        Real.mul_rpow (by norm_num) ha

      _ ≤ 4 * a ^ (3/2 : ℝ) :=
        mul_le_mul_of_nonneg_right
          htwo (Real.rpow_nonneg ha _)

      _ ≤ _ := by
        have hp := Real.rpow_nonneg hb (3/2 : ℝ)
        linarith


/-- Extend a nonnegative-input strong
    three-halves estimate to signed inputs. -/
theorem direct_strong_three_halves_signed
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hrow : ∀ x, Integrable (K x) μ)
    {B C : ℝ}
    (hB : 0 ≤ B)
    (hC : 0 ≤ C)
    (hbound : ∀ x,
      (∫ y, |K x y| ∂μ) ≤ B)

    (hstrong : ∀ (g : X → ℝ),
      Measurable g →
      (∀ x, 0 ≤ g x) →
      (∃ M : ℝ, 0 ≤ M ∧
        ∀ x, g x ≤ M) →

      (∫ x,
        |directApply μ K g x| ^
          (3/2 : ℝ) ∂μ) ≤
        C * (∫ x,
          (g x) ^ (3/2 : ℝ) ∂μ))

    (f : X → ℝ)
    (hfm : Measurable f)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hf : ∀ x, |f x| ≤ M) :

    (∫ x,
      |directApply μ K f x| ^
        (3/2 : ℝ) ∂μ) ≤
      4*C *
        (∫ x, |f x| ^
          (3/2 : ℝ) ∂μ) := by

  let p : X → ℝ :=
    fun x => max (f x) 0

  let q : X → ℝ :=
    fun x => max (-f x) 0

  have hp : Measurable p :=
    hfm.max measurable_const

  have hq : Measurable q :=
    hfm.neg.max measurable_const

  have hp₀ (x : X) : 0 ≤ p x :=
    le_max_right _ _

  have hq₀ (x : X) : 0 ≤ q x :=
    le_max_right _ _

  have hbp (x : X) : p x ≤ M := by
    apply max_le
    · exact (le_abs_self (f x)).trans (hf x)
    · exact hM

  have hbq (x : X) : q x ≤ M := by
    apply max_le
    · exact (neg_le_abs (f x)).trans (hf x)
    · exact hM

  have habp (x : X) : |p x| ≤ M := by
    rw [abs_of_nonneg (hp₀ x)]
    exact hbp x

  have habq (x : X) : |q x| ≤ M := by
    rw [abs_of_nonneg (hq₀ x)]
    exact hbq x

  have hsplit :
      f = fun x => p x - q x := by

    funext x

    by_cases hx : 0 ≤ f x

    · simp [p, q, max_eq_left hx,
        max_eq_right (neg_nonpos.mpr hx)]

    · have hx' : f x ≤ 0 :=
        le_of_not_ge hx

      simp [p, q, max_eq_right hx',
        max_eq_left (neg_nonneg.mpr hx')]

  have hTf (x : X) :
      directApply μ K f x =
        directApply μ K p x -
          directApply μ K q x := by

    calc
      _ =
          directApply μ K
            (fun x => p x - q x) x :=
        congrArg
          (fun g => directApply μ K g x)
          hsplit

      _ = _ :=
        directApply_sub
          μ K hK hrow p q hp hq
          habp habq x

  have hmass (x : X) :
      (p x) ^ (3/2 : ℝ) +
        (q x) ^ (3/2 : ℝ) =
          |f x| ^ (3/2 : ℝ) := by

    by_cases hx : 0 ≤ f x

    · simp [p, q, max_eq_left hx,
        max_eq_right (neg_nonpos.mpr hx),
        abs_of_nonneg hx]

    · have hx' : f x ≤ 0 :=
        le_of_not_ge hx

      simp [p, q, max_eq_right hx',
        max_eq_left (neg_nonneg.mpr hx'),
        abs_of_nonpos hx']

  have hpoint (x : X) :
      |directApply μ K f x| ^
        (3/2 : ℝ) ≤

      4 * (|directApply μ K p x| ^
          (3/2 : ℝ) +
        |directApply μ K q x| ^
          (3/2 : ℝ)) := by

    rw [hTf]

    have ht :
        |directApply μ K p x -
          directApply μ K q x| ≤
          |directApply μ K p x| +
            |directApply μ K q x| := by

      simpa only [sub_eq_add_neg, abs_neg]
        using abs_add_le
          (directApply μ K p x)
          (-directApply μ K q x)

    calc
      _ ≤
          (|directApply μ K p x| +
            |directApply μ K q x|) ^
              (3/2 : ℝ) :=
        Real.rpow_le_rpow
          (abs_nonneg _) ht (by norm_num)

      _ ≤ _ :=
        direct_three_halves_add_bound
          (abs_nonneg _) (abs_nonneg _)

  have hi
      (g : X → ℝ)
      (hgm : Measurable g)
      (hbg : ∀ x, |g x| ≤ M) :
      Integrable
        (fun x =>
          |directApply μ K g x| ^
            (3/2 : ℝ)) μ := by

    apply direct_three_halves_integrable
      μ (fun x => |directApply μ K g x|)
      (directApply_measurable
        μ K hK g hgm).abs
      (fun _ => abs_nonneg _)
      (show 0 ≤ M*B by positivity)

    intro x

    exact directApply_pointwise_bound
      μ K hK hrow hB hbound
      g hgm hM hbg x

  have hfi := hi f hfm hf
  have hpi := hi p hp habp
  have hqi := hi q hq habq

  have hpstrong :=
    hstrong p hp hp₀ ⟨M, hM, hbp⟩

  have hqstrong :=
    hstrong q hq hq₀ ⟨M, hM, hbq⟩

  have hpmi :=
    direct_three_halves_integrable
      μ p hp hp₀ hM hbp

  have hqmi :=
    direct_three_halves_integrable
      μ q hq hq₀ hM hbq

  have hmassint :
      (∫ x, (p x) ^ (3/2 : ℝ) ∂μ) +
        (∫ x, (q x) ^ (3/2 : ℝ) ∂μ) =
          ∫ x, |f x| ^ (3/2 : ℝ) ∂μ := by

    rw [← integral_add hpmi hqmi]

    apply integral_congr_ae

    exact Eventually.of_forall hmass

  calc
    _ ≤
        ∫ x,
          4 * (|directApply μ K p x| ^
              (3/2 : ℝ) +
            |directApply μ K q x| ^
              (3/2 : ℝ)) ∂μ :=

      integral_mono hfi
        ((hpi.add hqi).const_mul 4)
        hpoint

    _ =
        4 * (
          (∫ x, |directApply μ K p x| ^
            (3/2 : ℝ) ∂μ) +
          (∫ x, |directApply μ K q x| ^
            (3/2 : ℝ) ∂μ)) := by

      rw [integral_const_mul,
        integral_add hpi hqi]

    _ ≤
        4 * (C *
          (∫ x, (p x) ^ (3/2 : ℝ) ∂μ) +
          C *
          (∫ x, (q x) ^ (3/2 : ℝ) ∂μ)) :=

      mul_le_mul_of_nonneg_left
        (add_le_add hpstrong hqstrong)
        (by norm_num)

    _ =
        4*C *
          ((∫ x, (p x) ^ (3/2 : ℝ) ∂μ) +
            (∫ x, (q x) ^ (3/2 : ℝ) ∂μ)) := by
      ring

    _ = _ := by rw [hmassint]

end StrongThreeHalves

end Mazya60.Direct

#print axioms Mazya60.Direct.direct_three_halves_weight_one
#print axioms Mazya60.Direct.direct_three_halves_weight_two
#print axioms Mazya60.Direct.direct_strong_three_halves_nonnegative
#print axioms Mazya60.Direct.direct_three_halves_add_bound
#print axioms Mazya60.Direct.direct_strong_three_halves_signed
