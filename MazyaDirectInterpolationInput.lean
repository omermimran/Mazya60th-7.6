
import Mathlib
import MazyaDirectAtomic
import MazyaDirectApproximation
import MazyaDirectApproximationCells
import MazyaDirectWeakOne
import MazyaDirectInterpolation
open Set Metric MeasureTheory Filter
open scoped ENNReal BigOperators Topology

noncomputable section

namespace Mazya60.Direct

section KernelInput

variable {X : Type*}
  [MetricSpace X]
  [SecondCountableTopology X]
  [MeasurableSpace X]
  [BorelSpace X]

/-- The actual integral operator, without
    restriction to a subset of its input. -/
def directApply
    (μ : Measure X)
    (K : X → X → ℝ)
    (f : X → ℝ)
    (x : X) : ℝ :=
  ∫ y, K x y * f y ∂μ


theorem directApply_eq_operatorOn
    (μ : Measure X)
    (K : X → X → ℝ)
    (f : X → ℝ) :
    directApply μ K f =
      approximationOperatorOn μ K f univ := by
  funext x
  change (∫ y, K x y * f y ∂μ) =
    ∫ y in (univ : Set X), K x y * f y ∂μ
  rw [Measure.restrict_univ]


theorem directApply_measurable
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (f : X → ℝ)
    (hf : Measurable f) :
    Measurable (directApply μ K f) := by
  rw [directApply_eq_operatorOn]
  exact approximation_operator_measurable
    μ K hK f hf univ


/-- The preliminary pointwise bound is used only
    to justify integration and duality, not as the
    final uniform operator estimate. -/
theorem directApply_pointwise_bound
    (μ : Measure X)
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hrow : ∀ x, Integrable (K x) μ)
    {B : ℝ}
    (hB : 0 ≤ B)
    (hbound : ∀ x,
      (∫ y, |K x y| ∂μ) ≤ B)
    (f : X → ℝ)
    (hfm : Measurable f)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hf : ∀ x, |f x| ≤ M)
    (x : X) :
    |directApply μ K f x| ≤ M * B := by
  unfold directApply
  calc
    _ ≤ ∫ y, |K x y * f y| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ y, M * |K x y| ∂μ := by
      apply integral_mono
        (approximation_row_mul
          μ K hK hrow f hfm hf x).abs
        ((hrow x).abs.const_mul M)
      intro y
      change |K x y * f y| ≤ M * |K x y|
      rw [abs_mul]
      calc
        _ ≤ |K x y| * M :=
          mul_le_mul_of_nonneg_left
            (hf y) (abs_nonneg _)
        _ = _ := mul_comm _ _
    _ = M * (∫ y, |K x y| ∂μ) :=
      integral_const_mul _ _
    _ ≤ M * B :=
      mul_le_mul_of_nonneg_left (hbound x) hM


theorem directApply_integrable
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hrow : ∀ x, Integrable (K x) μ)
    {B : ℝ}
    (hB : 0 ≤ B)
    (hbound : ∀ x,
      (∫ y, |K x y| ∂μ) ≤ B)
    (f : X → ℝ)
    (hfm : Measurable f)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hf : ∀ x, |f x| ≤ M) :
    Integrable (directApply μ K f) μ := by
  rw [directApply_eq_operatorOn]
  exact approximation_operator_integrable
    μ K hK hrow hB hbound
    f hfm hM hf univ


theorem directApply_add
    (μ : Measure X)
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hrow : ∀ x, Integrable (K x) μ)
    (f g : X → ℝ)
    (hf : Measurable f)
    (hg : Measurable g)
    {M N : ℝ}
    (hbf : ∀ x, |f x| ≤ M)
    (hbg : ∀ x, |g x| ≤ N)
    (x : X) :
    directApply μ K (fun y => f y + g y) x =
      directApply μ K f x +
        directApply μ K g x := by
  unfold directApply
  simp_rw [mul_add]
  exact integral_add
    (approximation_row_mul μ K hK hrow f hf hbf x)
    (approximation_row_mul μ K hK hrow g hg hbg x)


theorem directApply_sub
    (μ : Measure X)
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hrow : ∀ x, Integrable (K x) μ)
    (f g : X → ℝ)
    (hf : Measurable f)
    (hg : Measurable g)
    {M N : ℝ}
    (hbf : ∀ x, |f x| ≤ M)
    (hbg : ∀ x, |g x| ≤ N)
    (x : X) :
    directApply μ K (fun y => f y - g y) x =
      directApply μ K f x -
        directApply μ K g x := by
  unfold directApply
  simp_rw [mul_sub]
  exact integral_sub
    (approximation_row_mul μ K hK hrow f hf hbf x)
    (approximation_row_mul μ K hK hrow g hg hbg x)


/-- Distribution subadditivity for sums. -/
theorem direct_tail_add
    (μ : Measure X) [IsFiniteMeasure μ]
    (f g : X → ℝ)
    (t : ℝ) :
    μ.real {x | 2*t < |f x + g x|} ≤
      μ.real {x | t < |f x|} +
        μ.real {x | t < |g x|} := by
  have hs :
      {x | 2*t < |f x + g x|} ⊆
        {x | t < |f x|} ∪
          {x | t < |g x|} := by
    intro x hx
    change 2*t < |f x + g x| at hx
    by_contra hn
    have h₁ : |f x| ≤ t :=
      le_of_not_gt (fun h => hn (Or.inl h))
    have h₂ : |g x| ≤ t :=
      le_of_not_gt (fun h => hn (Or.inr h))
    linarith [abs_add_le (f x) (g x)]
  exact
    (ENNReal.toReal_mono
      (measure_ne_top μ _)
      (measure_mono hs)).trans
      (real_mass_union_le μ _ _)


/-- Distribution subadditivity for differences. -/
theorem direct_tail_sub
    (μ : Measure X) [IsFiniteMeasure μ]
    (f g : X → ℝ)
    (t : ℝ) :
    μ.real {x | 2*t < |f x - g x|} ≤
      μ.real {x | t < |f x|} +
        μ.real {x | t < |g x|} := by
  simpa only [← sub_eq_add_neg, abs_neg] using
    direct_tail_add μ f (fun x => -g x) t


/-- Extend weak type (1,1) from nonnegative inputs
    to all bounded real measurable inputs. -/
theorem direct_weak_one_signed
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hrow : ∀ x, Integrable (K x) μ)
    {A : ℝ}
    (hA : 0 ≤ A)
    (hweak : ∀ (g : X → ℝ),
      Measurable g →
      (∀ x, 0 ≤ g x) →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ x, |g x| ≤ M) →
      ∀ t > 0,
        μ.real {x | t < |directApply μ K g x|} ≤
          A * (∫ x, g x ∂μ) / t)
    (f : X → ℝ)
    (hfm : Measurable f)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hf : ∀ x, |f x| ≤ M)
    {t : ℝ}
    (ht : 0 < t) :
    μ.real {x | t < |directApply μ K f x|} ≤
      2 * A * (∫ x, |f x| ∂μ) / t := by
  let p : X → ℝ := fun x => max (f x) 0
  let q : X → ℝ := fun x => max (-f x) 0

  have hp : Measurable p :=
    hfm.max measurable_const
  have hq : Measurable q :=
    hfm.neg.max measurable_const

  have hp₀ (x : X) : 0 ≤ p x :=
    le_max_right _ _
  have hq₀ (x : X) : 0 ≤ q x :=
    le_max_right _ _

  have hbp (x : X) : |p x| ≤ M := by
    rw [abs_of_nonneg (hp₀ x)]
    apply max_le
    · exact (le_abs_self (f x)).trans (hf x)
    · exact hM

  have hbq (x : X) : |q x| ≤ M := by
    rw [abs_of_nonneg (hq₀ x)]
    apply max_le
    · exact (neg_le_abs (f x)).trans (hf x)
    · exact hM

  have hpi : Integrable p μ :=
    (integrable_const M).mono'
      hp.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hbp x)

  have hqi : Integrable q μ :=
    (integrable_const M).mono'
      hq.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hbq x)

  have hsplit (x : X) :
      f x = p x - q x := by
    by_cases hx : 0 ≤ f x
    · simp [p, q, max_eq_left hx,
        max_eq_right (neg_nonpos.mpr hx)]
    · have hx' : f x ≤ 0 := le_of_not_ge hx
      simp [p, q, max_eq_right hx',
        max_eq_left (neg_nonneg.mpr hx')]

  have habs (x : X) :
      |f x| = p x + q x := by
    by_cases hx : 0 ≤ f x
    · simp [p, q, abs_of_nonneg hx,
        max_eq_left hx,
        max_eq_right (neg_nonpos.mpr hx)]
    · have hx' : f x ≤ 0 := le_of_not_ge hx
      simp [p, q, abs_of_nonpos hx',
        max_eq_right hx',
        max_eq_left (neg_nonneg.mpr hx')]

  have hTf (x : X) :
      directApply μ K f x =
        directApply μ K p x -
          directApply μ K q x := by
    have he : f = fun x => p x - q x :=
      funext hsplit
    calc
      _ = directApply μ K
          (fun x => p x - q x) x :=
        congrArg (fun g => directApply μ K g x) he
      _ = _ :=
        directApply_sub μ K hK hrow
          p q hp hq hbp hbq x

  have hmass :
      (∫ x, |f x| ∂μ) =
        (∫ x, p x ∂μ) + (∫ x, q x ∂μ) := by
    simp_rw [habs]
    exact integral_add hpi hqi

  have hpw :=
    hweak p hp hp₀ ⟨M, hM, hbp⟩
      (t/2) (by positivity)
  have hqw :=
    hweak q hq hq₀ ⟨M, hM, hbq⟩
      (t/2) (by positivity)

  have hu :=
    direct_tail_sub μ
      (directApply μ K p)
      (directApply μ K q) (t/2)

  rw [show 2 * (t/2) = t by ring] at hu

  calc
    _ = μ.real {x |
        t < |directApply μ K p x -
          directApply μ K q x|} := by
      simp_rw [hTf]
    _ ≤ _ := hu
    _ ≤ A * (∫ x, p x ∂μ) / (t/2) +
        A * (∫ x, q x ∂μ) / (t/2) :=
      add_le_add hpw hqw
    _ = _ := by
      rw [hmass]
      field_simp [ne_of_gt ht]
      <;> ring

end KernelInput


section WeightedLayerCake

variable {X : Type*}
  [MeasurableSpace X]

/-- Weighted layer cake for an integrable signed
    function h and a bounded nonnegative function g.

    Fubini is justified explicitly. -/
theorem direct_weighted_layer_cake
    (μ : Measure X) [IsFiniteMeasure μ]
    (h g : X → ℝ)
    (hhm : Measurable h)
    (hhi : Integrable h μ)
    (hgm : Measurable g)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hg₀ : ∀ x, 0 ≤ g x)
    (hgM : ∀ x, g x ≤ M) :
    (∫ x, h x * g x ∂μ) =
      ∫ s in Ioc (0 : ℝ) M,
        ∫ x in {x | s < g x}, h x ∂μ := by
  let ν : Measure ℝ :=
    volume.restrict (Ioc 0 M)

  letI : IsFiniteMeasure ν := ⟨by
    change volume.restrict (Ioc (0 : ℝ) M)
      univ < ⊤
    rw [Measure.restrict_apply_univ]
    simp [Real.volume_Ioc]⟩

  let R : Set (X × ℝ) :=
    {p | p.2 < g p.1}

  let H : X × ℝ → ℝ :=
    R.indicator (fun p => h p.1)

  have hR : MeasurableSet R :=
    measurableSet_lt measurable_snd
      (hgm.comp measurable_fst)

  have hHm : Measurable H :=
    (hhm.comp measurable_fst).indicator hR

  have hHi (x : X) :
      Integrable (fun s => H (x, s)) ν := by
    have he :
        (fun s => H (x, s)) =
          (Iio (g x)).indicator
            (fun _ : ℝ => h x) := by
      funext s
      by_cases hs : s < g x <;>
        simp [H, R, hs]
    rw [he]
    exact (integrable_const (h x)).indicator
      measurableSet_Iio

  have hHbound (x : X) (s : ℝ) :
      ‖H (x, s)‖ ≤ |h x| := by
    by_cases hs : s < g x <;>
      simp [H, R, hs, Real.norm_eq_abs,
        abs_nonneg]

  have hν : ν.real univ = M := by
    change
      (volume.restrict (Ioc (0 : ℝ) M) univ).toReal =
        M
    rw [Measure.restrict_apply_univ]
    simpa [Measure.real] using
      (Real.volume_real_Ioc_of_le hM)

  have hnorm (x : X) :
      (∫ s, ‖H (x, s)‖ ∂ν) ≤
        M * |h x| := by
    calc
      _ ≤ ∫ _s : ℝ, |h x| ∂ν :=
        integral_mono (hHi x).norm
          (integrable_const _) (hHbound x)
      _ = _ := by
        rw [integral_const, hν, smul_eq_mul]

  have hprod : Integrable H (μ.prod ν) := by
    apply (integrable_prod_iff
      hHm.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall hHi, ?_⟩
    have hm :=
      hHm.norm.stronglyMeasurable.integral_prod_right'
        (ν := ν)
    refine (hhi.abs.const_mul M).mono'
      hm.aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,
      abs_of_nonneg
        (integral_nonneg fun _ => norm_nonneg _)]
    exact hnorm x

  have hinner (x : X) :
      (∫ s, H (x, s) ∂ν) = h x * g x := by
    have he :
        (fun s => H (x, s)) =
          (Iio (g x)).indicator
            (fun _ : ℝ => h x) := by
      funext s
      by_cases hs : s < g x <;>
        simp [H, R, hs]
    rw [he, integral_indicator measurableSet_Iio]
    change
      (∫ s, h x ∂
        ((volume.restrict (Ioc (0 : ℝ) M)).restrict
          (Iio (g x)))) = _
    rw [Measure.restrict_restrict measurableSet_Iio]
    have hset :
        Iio (g x) ∩ Ioc 0 M = Ioo 0 (g x) := by
      ext s
      constructor
      · intro hs
        exact ⟨hs.2.1, hs.1⟩
      · intro hs
        exact ⟨hs.2, hs.1,
          hs.2.le.trans (hgM x)⟩
    rw [hset, setIntegral_const,
      Real.volume_real_Ioo_of_le (hg₀ x),
      smul_eq_mul]
    ring

  have houter (s : ℝ) :
      (∫ x, H (x, s) ∂μ) =
        ∫ x in {x | s < g x}, h x ∂μ := by
    have he :
        (fun x => H (x, s)) =
          {x | s < g x}.indicator h := by
      funext x
      by_cases hs : s < g x <;>
        simp [H, R, hs]
    rw [he, integral_indicator
      (measurableSet_lt measurable_const hgm)]

  calc
    _ = ∫ x, ∫ s, H (x, s) ∂ν ∂μ := by
      simp_rw [hinner]
    _ = ∫ s, ∫ x, H (x, s) ∂μ ∂ν :=
      integral_integral_swap hprod
    _ = _ := by
      simp_rw [houter]
      rfl

end WeightedLayerCake


section RestrictedInput

variable {X : Type*}
  [MetricSpace X]
  [SecondCountableTopology X]
  [MeasurableSpace X]
  [BorelSpace X]

/-- Measurability of the indicator integral. -/
theorem direct_indicator_measurable
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (E : Set X) :
    Measurable (indicatorIntegral μ K E) := by
  unfold indicatorIntegral
  exact
    (hK.stronglyMeasurable.integral_prod_right'
      (ν := μ.restrict E)).measurable


theorem direct_indicator_integrable
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hrow : ∀ x, Integrable (K x) μ)
    {B : ℝ}
    (hB : 0 ≤ B)
    (hbound : ∀ x,
      (∫ y, |K x y| ∂μ) ≤ B)
    (E : Set X) :
    Integrable (indicatorIntegral μ K E) μ := by
  refine (integrable_const B).mono'
    (direct_indicator_measurable
      μ K hK E).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs]
  unfold indicatorIntegral
  exact abs_integral_le_integral_abs.trans
    ((setIntegral_le_integral (hrow x).abs
      (Eventually.of_forall
        fun _ => abs_nonneg _)).trans (hbound x))


/-- Weighted symmetry of the integral operator
    against a single measurable indicator. -/
theorem direct_weighted_pair_swap
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ x, Integrable (K x) μ)
    {B : ℝ}
    (hB : 0 ≤ B)
    (hbound : ∀ x,
      (∫ y, |K x y| ∂μ) ≤ B)
    (f : X → ℝ)
    (hfm : Measurable f)
    {M : ℝ}
    (hf : ∀ x, |f x| ≤ M)
    (E : Set X) :
    (∫ x in E, directApply μ K f x ∂μ) =
      ∫ y, indicatorIntegral μ K E y * f y ∂μ := by
  have hbase :=
    kernel_restricted_prod_integrable
      μ K hK hrow hB hbound E univ

  rw [Measure.restrict_univ] at hbase

  let H : X × X → ℝ :=
    fun p => K p.1 p.2 * f p.2

  have hHm : Measurable H :=
    hK.mul (hfm.comp measurable_snd)

  have hprod :
      Integrable H ((μ.restrict E).prod μ) := by
    refine (hbase.abs.const_mul M).mono'
      hHm.aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro p
    change |K p.1 p.2 * f p.2| ≤
      M * |K p.1 p.2|
    rw [abs_mul]
    calc
      _ ≤ |K p.1 p.2| * M :=
        mul_le_mul_of_nonneg_left
          (hf p.2) (abs_nonneg _)
      _ = _ := mul_comm _ _

  calc
    _ = ∫ x in E, ∫ y, H (x, y) ∂μ ∂μ := rfl
    _ = ∫ y, ∫ x in E, H (x, y) ∂μ ∂μ :=
      integral_integral_swap hprod
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      change
        (∫ x in E, K x y * f y ∂μ) =
          indicatorIntegral μ K E y * f y
      have he :
          (fun x => K x y * f y) =
            fun x => K y x * f y := by
        funext x
        rw [hsym x y]
      rw [he, integral_mul_const]
      rfl


/-- The truncated Lorentz distribution integral. -/
def directLorentzInput
    (μ : Measure X)
    (g : X → ℝ)
    (M : ℝ) : ℝ :=
  ∫ s in Ioc (0 : ℝ) M,
    Real.sqrt (μ.real {x | s < g x})


theorem directLorentzInput_nonneg
    (μ : Measure X)
    (g : X → ℝ)
    (M : ℝ) :
    0 ≤ directLorentzInput μ g M := by
  unfold directLorentzInput
  exact integral_nonneg
    (fun _ => Real.sqrt_nonneg _)


/-- The distribution function and its square root
    are measurable because they are decreasing. -/
theorem direct_distribution_sqrt_measurable
    (μ : Measure X) [IsFiniteMeasure μ]
    (g : X → ℝ) :
    Measurable
      (fun s : ℝ =>
        Real.sqrt (μ.real {x | s < g x})) := by
  apply Antitone.measurable
  intro s t hst
  apply Real.sqrt_le_sqrt
  exact ENNReal.toReal_mono
    (measure_ne_top μ _)
    (measure_mono
      (fun x (hx : t < g x) => hst.trans_lt hx))


theorem direct_distribution_sqrt_integrable
    (μ : Measure X) [IsFiniteMeasure μ]
    (g : X → ℝ)
    (M : ℝ) :
    IntegrableOn
      (fun s : ℝ =>
        Real.sqrt (μ.real {x | s < g x}))
      (Ioc 0 M) volume := by
  let ν : Measure ℝ :=
    volume.restrict (Ioc 0 M)
  letI : IsFiniteMeasure ν := ⟨by
    change
      volume.restrict (Ioc (0 : ℝ) M) univ < ⊤
    rw [Measure.restrict_apply_univ]
    simp [Real.volume_Ioc]⟩
  change Integrable _ ν
  refine
    (integrable_const (Real.sqrt (μ.real univ))).mono'
      (direct_distribution_sqrt_measurable
        μ g).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_sqrt
  exact ENNReal.toReal_mono
    (measure_ne_top μ univ)
    (measure_mono (subset_univ _))


/-- Extend the restricted signed pair estimate
    from indicators to bounded nonnegative inputs. -/
theorem direct_lorentz_pair
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ x, Integrable (K x) μ)
    {B J : ℝ}
    (hB : 0 ≤ B)
    (hJ : 0 ≤ J)
    (hbound : ∀ x,
      (∫ y, |K x y| ∂μ) ≤ B)
    (hpair : ∀ E F : Set X,
      MeasurableSet E → MeasurableSet F →
      |∫ x in E, indicatorIntegral μ K F x ∂μ| ≤
        J * Real.sqrt (μ.real E) *
          Real.sqrt (μ.real F))
    (g : X → ℝ)
    (hgm : Measurable g)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hg₀ : ∀ x, 0 ≤ g x)
    (hgM : ∀ x, g x ≤ M)
    (E : Set X)
    (hE : MeasurableSet E) :
    |∫ x in E, directApply μ K g x ∂μ| ≤
      J * Real.sqrt (μ.real E) *
        directLorentzInput μ g M := by
  have hbg (x : X) : |g x| ≤ M := by
    rw [abs_of_nonneg (hg₀ x)]
    exact hgM x

  let h := indicatorIntegral μ K E
  let ν : Measure ℝ :=
    volume.restrict (Ioc 0 M)

  have hhm : Measurable h :=
    direct_indicator_measurable μ K hK E

  have hhi : Integrable h μ :=
    direct_indicator_integrable
      μ K hK hrow hB hbound E

  have hlayer :=
    direct_weighted_layer_cake
      μ h g hhm hhi hgm hM hg₀ hgM

  have hswap :=
    direct_weighted_pair_swap
      μ K hK hsym hrow hB hbound
      g hgm hbg E

  change
    (∫ x in E, directApply μ K g x ∂μ) =
      ∫ y, h y * g y ∂μ at hswap

  rw [hswap, hlayer]

  let A := J * Real.sqrt (μ.real E)

  have hA : 0 ≤ A := by
    dsimp [A]
    positivity

  let L : ℝ → ℝ :=
    fun s => ∫ x in {x | s < g x}, h x ∂μ

  have hLm : Measurable L := by
    let R : Set (ℝ × X) :=
      {p | p.1 < g p.2}
    have hR : MeasurableSet R :=
      measurableSet_lt measurable_fst
        (hgm.comp measurable_snd)
    have hm : Measurable
        (R.indicator (fun p => h p.2)) :=
      (hhm.comp measurable_snd).indicator hR
    have he (s : ℝ) :
        (∫ x, R.indicator
          (fun p => h p.2) (s, x) ∂μ) =
          L s := by
      have heq :
          (fun x => R.indicator
            (fun p => h p.2) (s, x)) =
              {x | s < g x}.indicator h := by
        funext x
        by_cases hs : s < g x <;>
          simp [R, hs]
      rw [heq, integral_indicator
        (measurableSet_lt measurable_const hgm)]
    have hm' :=
      (hm.stronglyMeasurable.integral_prod_right'
        (ν := μ)).measurable
    have heq :
        (fun s => ∫ x, R.indicator
          (fun p => h p.2) (s, x) ∂μ) = L :=
      funext he
    rw [← heq]
    exact hm'

  have hLbound (s : ℝ) :
      |L s| ≤ A *
        Real.sqrt (μ.real {x | s < g x}) := by
    have hh :=
      hpair {x | s < g x} E
        (measurableSet_lt measurable_const hgm) hE
    change
      |L s| ≤ J * Real.sqrt
        (μ.real {x | s < g x}) *
          Real.sqrt (μ.real E) at hh
    calc
      _ ≤ _ := hh
      _ = _ := by dsimp [A]; ring

  have hmajor :
      Integrable
        (fun s : ℝ =>
          A * Real.sqrt (μ.real {x | s < g x}))
        ν :=
    (direct_distribution_sqrt_integrable
      μ g M).const_mul A

  have hLi : Integrable L ν := by
    refine hmajor.mono'
      hLm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs]
      exact hLbound s

  change
    |∫ s, L s ∂ν| ≤
      A * directLorentzInput μ g M

  calc
    _ ≤ ∫ s, |L s| ∂ν :=
      abs_integral_le_integral_abs
    _ ≤ ∫ s, A *
          Real.sqrt (μ.real {x | s < g x}) ∂ν :=
      integral_mono hLi.abs hmajor hLbound
    _ = _ := by
      rw [integral_const_mul]
      rfl


/-- The Lorentz weak-L² estimate needed for
    the elementary interpolation argument. -/
theorem direct_lorentz_weak_two
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ x, Integrable (K x) μ)
    {B J : ℝ}
    (hB : 0 ≤ B)
    (hJ : 0 ≤ J)
    (hbound : ∀ x,
      (∫ y, |K x y| ∂μ) ≤ B)
    (hpair : ∀ E F : Set X,
      MeasurableSet E → MeasurableSet F →
      |∫ x in E, indicatorIntegral μ K F x ∂μ| ≤
        J * Real.sqrt (μ.real E) *
          Real.sqrt (μ.real F))
    (g : X → ℝ)
    (hgm : Measurable g)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hg₀ : ∀ x, 0 ≤ g x)
    (hgM : ∀ x, g x ≤ M)
    {t : ℝ}
    (ht : 0 < t) :
    μ.real {x | t < |directApply μ K g x|} ≤
      (2 * J * directLorentzInput μ g M)^2 /
        t^2 := by
  let T := directApply μ K g
  let L := directLorentzInput μ g M

  have hL : 0 ≤ L :=
    directLorentzInput_nonneg μ g M

  have hbg (x : X) : |g x| ≤ M := by
    rw [abs_of_nonneg (hg₀ x)]
    exact hgM x

  have hTm : Measurable T :=
    directApply_measurable μ K hK g hgm

  have hTi : Integrable T μ :=
    directApply_integrable
      μ K hK hrow hB hbound
      g hgm hM hbg

  have hsigned (E : Set X)
      (hE : MeasurableSet E) :
      |∫ x in E, T x ∂μ| ≤
        (J * L) * Real.sqrt (μ.real E) := by
    have hh :=
      direct_lorentz_pair
        μ K hK hsym hrow hB hJ hbound
        hpair g hgm hM hg₀ hgM E hE
    calc
      _ ≤ J * Real.sqrt (μ.real E) * L := hh
      _ = _ := by ring

  have habs (E : Set X)
      (hE : MeasurableSet E) :
      (∫ x in E, |T x| ∂μ) ≤
        (2 * J * L) * Real.sqrt (μ.real E) := by
    have hh :=
      restricted_abs μ T hTm hTi
        (A := J * L)
        (mul_nonneg hJ hL)
        hsigned E hE
    calc
      _ ≤ 2 * (J * L) *
          Real.sqrt (μ.real E) := hh
      _ = _ := by ring

  have hw :=
    weak_two_of_restricted_abs
      μ T hTm hTi
      (A := 2 * J * L)
      (by positivity) habs ht

  have hsub :
      {x | t < |T x|} ⊆
        {x | t ≤ |T x|} := by
    intro x hx
    change t < |T x| at hx
    change t ≤ |T x|
    exact le_of_lt hx

  exact
    (ENNReal.toReal_mono
      (measure_ne_top μ _)
      (measure_mono hsub)).trans hw
end RestrictedInput

end Mazya60.Direct

#print axioms Mazya60.Direct.directApply_add
#print axioms Mazya60.Direct.directApply_sub
#print axioms Mazya60.Direct.direct_weak_one_signed
#print axioms Mazya60.Direct.direct_weighted_layer_cake
#print axioms Mazya60.Direct.direct_weighted_pair_swap
#print axioms Mazya60.Direct.direct_lorentz_pair
#print axioms Mazya60.Direct.direct_lorentz_weak_two
