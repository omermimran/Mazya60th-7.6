
import Mathlib
import MazyaDirectStrongThreeHalves

open Set Metric MeasureTheory Filter
open scoped ENNReal BigOperators Topology

noncomputable section

namespace Mazya60.Direct

section Duality

variable {X : Type*}
  [MetricSpace X]
  [SecondCountableTopology X]
  [MeasurableSpace X]
  [BorelSpace X]

/-- Bounded measurable functions on a finite
    measure space belong to every Lp space. -/
theorem direct_bounded_memLp
    (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ)
    (hfm : Measurable f)
    {M : ℝ}
    (hf : ∀ x, |f x| ≤ M)
    (p : ℝ≥0∞) :
    MemLp f p μ := by
  apply MemLp.of_bound
    hfm.aestronglyMeasurable M
  apply Eventually.of_forall
  intro x
  simpa only [Real.norm_eq_abs] using hf x


/-- Integrability of the product of two
    bounded measurable real functions. -/
theorem direct_bounded_mul_integrable
    (μ : Measure X) [IsFiniteMeasure μ]
    (f g : X → ℝ)
    (hf : Measurable f)
    (hg : Measurable g)
    {M N : ℝ}
    (hM : 0 ≤ M)
    (hN : 0 ≤ N)
    (hbf : ∀ x, |f x| ≤ M)
    (hbg : ∀ x, |g x| ≤ N) :
    Integrable (fun x => f x * g x) μ := by

  refine
    (integrable_const (M*N)).mono'
      (hf.mul hg).aestronglyMeasurable ?_

  apply Eventually.of_forall
  intro x

  rw [Real.norm_eq_abs, abs_mul]

  exact mul_le_mul
    (hbf x) (hbg x)
    (abs_nonneg _) hM


/-- Self-adjointness of the integral operator
    on bounded measurable real functions.

    Product integrability is established before
    applying Fubini. -/
theorem directApply_selfAdjoint
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ x, Integrable (K x) μ)
    {B : ℝ}
    (hB : 0 ≤ B)
    (hbound : ∀ x,
      (∫ y, |K x y| ∂μ) ≤ B)
    (f g : X → ℝ)
    (hfm : Measurable f)
    (hgm : Measurable g)
    {M N : ℝ}
    (hM : 0 ≤ M)
    (hN : 0 ≤ N)
    (hf : ∀ x, |f x| ≤ M)
    (hg : ∀ x, |g x| ≤ N) :

    (∫ x,
      directApply μ K f x * g x ∂μ) =
      ∫ x, f x * directApply μ K g x ∂μ := by

  let H : X × X → ℝ :=
    fun p => g p.1 * (K p.1 p.2 * f p.2)

  have hHm : Measurable H := by
    exact
      (hgm.comp measurable_fst).mul
        (hK.mul (hfm.comp measurable_snd))

  have hrowi (x : X) :
      Integrable (fun y => H (x,y)) μ := by

    refine
      ((hrow x).norm.const_mul
        (N*M)).mono'
          (hHm.comp
            (measurable_const.prodMk
              measurable_id)).aestronglyMeasurable ?_

    apply Eventually.of_forall
    intro y

    change
      ‖g x * (K x y * f y)‖ ≤
        N*M * ‖K x y‖

    simp only [Real.norm_eq_abs, abs_mul]

    calc
      _ = (|g x| * |f y|) *
          |K x y| := by ring

      _ ≤ (N*M) * |K x y| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul
            (hg x) (hf y)
            (abs_nonneg _) hN)
          (abs_nonneg _)

  have hnormi (x : X) :
      Integrable
        (fun y => N*M * |K x y|) μ := by
    exact (hrow x).abs.const_mul (N*M)

  have hnormbound (x : X) :
      (∫ y, ‖H (x,y)‖ ∂μ) ≤
        N*M*B := by

    calc
      _ ≤ ∫ y, N*M * |K x y| ∂μ := by

        apply integral_mono
          (hrowi x).norm (hnormi x)

        intro y

        change
          ‖g x * (K x y * f y)‖ ≤
            N*M * |K x y|

        simp only [Real.norm_eq_abs, abs_mul]

        calc
          _ = (|g x| * |f y|) *
              |K x y| := by ring
          _ ≤ _ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul
                (hg x) (hf y)
                (abs_nonneg _) hN)
              (abs_nonneg _)

      _ = N*M *
          (∫ y, |K x y| ∂μ) := by
        rw [integral_const_mul]

      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (hbound x) (mul_nonneg hN hM)

  have hinnerMeas :
      AEStronglyMeasurable
        (fun x => ∫ y, ‖H (x,y)‖ ∂μ) μ := by

    have hm :
        AEStronglyMeasurable
          (fun p : X × X => ‖H p‖)
          (μ.prod μ) :=
      hHm.norm.aestronglyMeasurable

    exact hm.integral_prod_right'
  have houteri :
      Integrable
        (fun x => ∫ y, ‖H (x,y)‖ ∂μ) μ := by

    refine
      (integrable_const (N*M*B)).mono'
        hinnerMeas ?_

    apply Eventually.of_forall
    intro x

    rw [Real.norm_eq_abs,
      abs_of_nonneg
        (integral_nonneg
          (fun y => norm_nonneg (H (x,y))))]

    exact hnormbound x

  have hprod :
      Integrable H (μ.prod μ) :=
    (integrable_prod_iff
      hHm.aestronglyMeasurable).2
        ⟨Eventually.of_forall hrowi,
          houteri⟩

  calc
    (∫ x,
      directApply μ K f x * g x ∂μ) =
        ∫ x, ∫ y, H (x,y) ∂μ ∂μ := by

      apply integral_congr_ae

      apply Eventually.of_forall
      intro x

      change
        (∫ y, K x y * f y ∂μ) * g x =
          ∫ y, g x * (K x y * f y) ∂μ

      rw [integral_const_mul]
      ring

    _ = ∫ y, ∫ x, H (x,y) ∂μ ∂μ :=
      integral_integral_swap hprod

    _ = _ := by

      apply integral_congr_ae

      apply Eventually.of_forall
      intro y

      have he :
          (fun x => H (x,y)) =
            fun x => f y * (K y x * g x) := by

        funext x
        change
          g x * (K x y * f y) =
            f y * (K y x * g x)

        rw [hsym x y]
        ring

      change
        (∫ x, H (x,y) ∂μ) =
          f y * (∫ x, K y x * g x ∂μ)

      calc
        _ =
            ∫ x, f y * (K y x * g x) ∂μ :=
          congrArg (fun k : X → ℝ => ∫ x, k x ∂μ) he

        _ = _ := integral_const_mul _ _


/-- The explicit duality test converts the
    three-halves power into a cube. -/
theorem direct_dual_test_power (a : ℝ) :
    abs (a * abs a) ^ (3/2 : ℝ) =
      (abs a)^3 := by

  rw [abs_mul, abs_abs]

  have he : abs a * abs a = (abs a)^2 := by
    ring

  rw [he]

  calc
    ((abs a)^2 : ℝ) ^ (3/2 : ℝ) =
        ((abs a) ^ (2 : ℝ)) ^
          (3/2 : ℝ) := by
      rw [Real.rpow_two]

    _ = (abs a) ^ ((2 : ℝ) * (3/2 : ℝ)) :=
      (Real.rpow_mul (abs_nonneg a) _ _).symm

    _ = (abs a) ^ (3 : ℝ) := by
      norm_num

    _ = (abs a)^3 := by
      simpa only [Nat.cast_ofNat] using
        (Real.rpow_natCast (abs a) 3)
/-- The product tested against the explicit
    duality function is exactly the cube. -/
theorem direct_dual_test_mul (a : ℝ) :
    a * (a * |a|) = |a|^3 := by

  calc
    _ = a^2 * |a| := by ring
    _ = |a|^2 * |a| := by rw [sq_abs]
    _ = _ := by ring


/-- Scalar form of the cancellation argument
    used in duality. -/
theorem direct_duality_cancel
    {U V C : ℝ}
    (hU : 0 ≤ U)
    (hV : 0 ≤ V)
    (hC : 0 ≤ C)
    (h :
      U ≤ V ^ (1/3 : ℝ) *
        (C*U) ^ (2/3 : ℝ)) :
    U ≤ C^2 * V := by

  by_cases hu : U = 0

  · rw [hu]
    positivity

  · have hu' : 0 < U :=
      lt_of_le_of_ne hU (Ne.symm hu)

    have hmul :
        (C*U) ^ (2/3 : ℝ) =
          C ^ (2/3 : ℝ) *
            U ^ (2/3 : ℝ) :=
      Real.mul_rpow hC hU

    rw [hmul] at h

    have hp : 0 < U ^ (2/3 : ℝ) :=
      Real.rpow_pos_of_pos hu' _

    have he :
        U ^ (1/3 : ℝ) *
          U ^ (2/3 : ℝ) = U := by

      rw [← Real.rpow_add hu']
      norm_num

    have hstep :
        U ^ (1/3 : ℝ) ≤
          V ^ (1/3 : ℝ) *
            C ^ (2/3 : ℝ) := by

      by_contra! hn

      have hlt :=
        mul_lt_mul_of_pos_right hn hp

      rw [he] at hlt

      nlinarith only [h, hlt]

    have hcube :=
      Real.rpow_le_rpow
        (Real.rpow_nonneg hU _)
        hstep (by norm_num : (0 : ℝ) ≤ 3)

    rw [Real.mul_rpow
          (Real.rpow_nonneg hV _)
          (Real.rpow_nonneg hC _),
        ← Real.rpow_mul hV,
        ← Real.rpow_mul hC,
        ← Real.rpow_mul hU] at hcube

    have he₁ :
        (1/3 : ℝ) * 3 = 1 := by norm_num

    have he₂ :
        (2/3 : ℝ) * 3 = 2 := by norm_num

    rw [he₁, he₂,
        Real.rpow_one,
        Real.rpow_one,
        Real.rpow_two] at hcube

    calc
      U ≤ V * C^2 := hcube
      _ = _ := by ring


/-- Strong L³ boundedness follows from
    strong L^(3/2) boundedness and symmetry.

    The conclusion is a cubic-moment estimate,
    with constant C². -/
theorem direct_strong_three
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ x, Integrable (K x) μ)
    {B C : ℝ}
    (hB : 0 ≤ B)
    (hC : 0 ≤ C)
    (hbound : ∀ x,
      (∫ y, |K x y| ∂μ) ≤ B)

    (hstrong : ∀ (g : X → ℝ),
      Measurable g →
      (∃ M : ℝ, 0 ≤ M ∧
        ∀ x, |g x| ≤ M) →
      (∫ x,
        |directApply μ K g x| ^
          (3/2 : ℝ) ∂μ) ≤
        C * (∫ x, |g x| ^
          (3/2 : ℝ) ∂μ))

    (f : X → ℝ)
    (hfm : Measurable f)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hf : ∀ x, |f x| ≤ M) :

    (∫ x,
      |directApply μ K f x|^3 ∂μ) ≤
      C^2 * (∫ x, |f x|^3 ∂μ) := by

  let u := directApply μ K f

  let L : ℝ := M*B

  have hL : 0 ≤ L := mul_nonneg hM hB

  have hum : Measurable u :=
    directApply_measurable μ K hK f hfm

  have hub (x : X) : |u x| ≤ L :=
    directApply_pointwise_bound
      μ K hK hrow hB hbound
      f hfm hM hf x

  let g : X → ℝ :=
    fun x => u x * |u x|

  have hgm : Measurable g :=
    hum.mul hum.abs

  have hgb (x : X) :
      |g x| ≤ L^2 := by

    change abs (u x * abs (u x)) ≤ L^2

    rw [abs_mul, abs_abs, pow_two]

    exact mul_le_mul
      (hub x) (hub x)
      (abs_nonneg _) hL

  let v := directApply μ K g

  have hvm : Measurable v :=
    directApply_measurable μ K hK g hgm

  have hvb (x : X) :
      |v x| ≤ L^2 * B :=
    directApply_pointwise_bound
      μ K hK hrow hB hbound
      g hgm (sq_nonneg L) hgb x

  let U : ℝ := ∫ x, |u x|^3 ∂μ
  let V : ℝ := ∫ x, |f x|^3 ∂μ

  let W : ℝ :=
    ∫ x, |v x| ^ (3/2 : ℝ) ∂μ

  have hU : 0 ≤ U :=
    integral_nonneg
      (fun x => pow_nonneg (abs_nonneg _) _)

  have hV : 0 ≤ V :=
    integral_nonneg
      (fun x => pow_nonneg (abs_nonneg _) _)

  have hW : 0 ≤ W :=
    integral_nonneg
      (fun x => Real.rpow_nonneg
        (abs_nonneg _) _)

  /- Apply the strong three-halves estimate
     to the explicit dual test g. -/

  have hgin :
      (∫ x, |g x| ^ (3/2 : ℝ) ∂μ)
        = U := by

    apply integral_congr_ae

    apply Eventually.of_forall
    intro x

    exact direct_dual_test_power (u x)

  have hWbound : W ≤ C*U := by

    have hh :=
      hstrong g hgm
        ⟨L^2, sq_nonneg L, hgb⟩

    rw [hgin] at hh

    exact hh

  /- Self-adjointness. -/

  have hpair :
      (∫ x, u x * g x ∂μ) =
        ∫ x, f x * v x ∂μ :=
    directApply_selfAdjoint
      μ K hK hsym hrow hB hbound
      f g hfm hgm
      hM (sq_nonneg L) hf hgb

  have htest :
      (∫ x, u x * g x ∂μ) = U := by

    apply integral_congr_ae

    apply Eventually.of_forall
    intro x

    exact direct_dual_test_mul (u x)

  have hpair' :
      U = ∫ x, f x * v x ∂μ :=
    htest.symm.trans hpair

  /- Absolute value estimate. -/

  have hfvi :
      Integrable (fun x => f x * v x) μ :=
    direct_bounded_mul_integrable
      μ f v hfm hvm
      hM (mul_nonneg (sq_nonneg L) hB)
      hf hvb

  have habsi :
      Integrable
        (fun x => |f x| * |v x|) μ := by

    apply direct_bounded_mul_integrable
      μ (fun x => |f x|)
      (fun x => |v x|)
      hfm.abs hvm.abs
      hM (mul_nonneg (sq_nonneg L) hB)

    · intro x
      simpa only [abs_abs] using hf x

    · intro x
      simpa only [abs_abs] using hvb x

  have habs :
      (∫ x, f x * v x ∂μ) ≤
        ∫ x, |f x| * |v x| ∂μ := by

    apply integral_mono hfvi habsi
    intro x

    change f x * v x ≤ |f x| * |v x|

    rw [← abs_mul]
    exact le_abs_self _
  /- Mathlib's Hölder inequality. -/

  have hfLp :
      MemLp f (ENNReal.ofReal 3) μ :=
    direct_bounded_memLp
      μ f hfm hf _

  have hvLp :
      MemLp v
        (ENNReal.ofReal (3/2 : ℝ)) μ :=
    direct_bounded_memLp
      μ v hvm hvb _

  have hpq :
      Real.HolderConjugate
        (3 : ℝ) (3/2 : ℝ) := by
    constructor <;> norm_num

  have hh :=
    integral_mul_norm_le_Lp_mul_Lq
      hpq hfLp hvLp

  simp only [Real.norm_eq_abs] at hh

  have he₁ :
      (1 : ℝ) / (3/2) = 2/3 := by
    norm_num

  rw [he₁] at hh

  have hpow :
      (fun x => |f x| ^ (3 : ℝ)) =
        fun x => |f x|^3 := by

    funext x
    exact Real.rpow_natCast _ 3

  rw [hpow] at hh

  have hholder :
      (∫ x, |f x| * |v x| ∂μ) ≤
        V ^ (1/3 : ℝ) *
          W ^ (2/3 : ℝ) :=
    hh

  have hfinal :
      U ≤ V ^ (1/3 : ℝ) *
        (C*U) ^ (2/3 : ℝ) := by

    calc
      U = ∫ x, f x * v x ∂μ := hpair'

      _ ≤ ∫ x, |f x| * |v x| ∂μ :=
        habs

      _ ≤ V ^ (1/3 : ℝ) *
          W ^ (2/3 : ℝ) :=
        hholder

      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow
            hW hWbound (by norm_num))
          (Real.rpow_nonneg hV _)

  exact direct_duality_cancel
    hU hV hC hfinal

end Duality

end Mazya60.Direct

#print axioms Mazya60.Direct.direct_bounded_memLp
#print axioms Mazya60.Direct.direct_bounded_mul_integrable
#print axioms Mazya60.Direct.directApply_selfAdjoint
#print axioms Mazya60.Direct.direct_dual_test_power
#print axioms Mazya60.Direct.direct_dual_test_mul
#print axioms Mazya60.Direct.direct_duality_cancel
#print axioms Mazya60.Direct.direct_strong_three
