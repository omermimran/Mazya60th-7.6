
import Mathlib
import MazyaDirectApproximation

open Set Metric MeasureTheory Filter
open scoped ENNReal BigOperators Topology

noncomputable section

namespace Mazya60.Direct

section ApproximationCells

variable {X : Type*}
  [MetricSpace X]
  [SecondCountableTopology X]
  [MeasurableSpace X]
  [BorelSpace X]

/-- The actual kernel operator restricted to
    a measurable portion of its input. -/
def approximationOperatorOn
    (μ : Measure X)
    (K : X → X → ℝ)
    (f : X → ℝ)
    (E : Set X)
    (x : X) : ℝ :=
  ∫ y in E, K x y * f y ∂μ


/-- Multiplication by a bounded measurable input
    preserves integrability of a kernel row. -/
theorem approximation_row_mul
    (μ : Measure X)
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hrow : ∀ x, Integrable (K x) μ)
    (f : X → ℝ)
    (hfm : Measurable f)
    {M : ℝ}
    (hf : ∀ y, |f y| ≤ M)
    (x : X) :
    Integrable (fun y => K x y * f y) μ := by
  refine ((hrow x).abs.const_mul M).mono'
    (((hK.comp
      (measurable_const.prodMk measurable_id)).mul
        hfm).aestronglyMeasurable) ?_
  apply Eventually.of_forall
  intro y
  rw [Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ |K x y| * M :=
      mul_le_mul_of_nonneg_left
        (hf y) (abs_nonneg _)
    _ = _ := mul_comm _ _


/-- The actual restricted kernel operator
    is measurable. -/
theorem approximation_operator_measurable
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (f : X → ℝ)
    (hfm : Measurable f)
    (E : Set X) :
    Measurable (approximationOperatorOn μ K f E) := by
  have hm :
      Measurable
        (Function.uncurry
          (fun x y : X => K x y * f y)) :=
    hK.mul (hfm.comp measurable_snd)
  exact
    (hm.stronglyMeasurable.integral_prod_right'
      (ν := μ.restrict E)).measurable


/-- Uniform absolute row bounds give integrability
    of the operator on every bounded input. -/
theorem approximation_operator_integrable
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hrow : ∀ x, Integrable (K x) μ)
    {B : ℝ}
    (hB : 0 ≤ B)
    (hbound : ∀ x, (∫ y, |K x y| ∂μ) ≤ B)
    (f : X → ℝ)
    (hfm : Measurable f)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hf : ∀ y, |f y| ≤ M)
    (E : Set X) :
    Integrable
      (approximationOperatorOn μ K f E) μ := by
  refine (integrable_const (M * B)).mono'
    (approximation_operator_measurable
      μ K hK f hfm E).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs]
  unfold approximationOperatorOn
  calc
    _ ≤ ∫ y in E, |K x y * f y| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ y in E, M * |K x y| ∂μ := by
      apply integral_mono
        (approximation_row_mul
          μ K hK hrow f hfm hf x).abs.integrableOn
        ((hrow x).abs.const_mul M).integrableOn
      intro y
      change |K x y * f y| ≤ M * |K x y|
      rw [abs_mul]
      calc
        |K x y| * |f y| ≤ |K x y| * M :=
          mul_le_mul_of_nonneg_left
            (hf y) (abs_nonneg _)
        _ = M * |K x y| := mul_comm _ _
    _ = M * (∫ y in E, |K x y| ∂μ) :=
      integral_const_mul _ _
    _ ≤ M * (∫ y, |K x y| ∂μ) := by
      apply mul_le_mul_of_nonneg_left _ hM
      exact setIntegral_le_integral
        (hrow x).abs
        (Eventually.of_forall
          fun _ => abs_nonneg _)
    _ ≤ M * B :=
      mul_le_mul_of_nonneg_left (hbound x) hM


/-- Every finite collection can be covered by
    a finite sequence indexed by natural numbers. -/
theorem approximation_enumerate_finset
    [Nonempty X] (F : Finset X) :
    ∃ n : ℕ, ∃ c : ℕ → X,
      ∀ x ∈ F, ∃ j < n, c j = x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      exact ⟨0,
        fun _ => Classical.choice inferInstance,
        by simp⟩
  | @insert a F ha ih =>
      obtain ⟨n, c, hc⟩ := ih
      refine ⟨n + 1, Function.update c n a, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with hx | hx
      · subst x
        exact ⟨n, Nat.lt_succ_self _, by simp⟩
      · obtain ⟨j, hj, heq⟩ := hc x hx
        refine ⟨j, Nat.lt_succ_of_lt hj, ?_⟩
        rw [Function.update_of_ne (ne_of_lt hj), heq]


/-- Compactness supplies finitely many balls
    of any prescribed positive radius. -/
theorem approximation_compact_cover
    [Nonempty X]
    {S : Set X}
    (hS : IsCompact S)
    {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ c : ℕ → X,
      S ⊆ allocatedBalls c (fun _ => δ) n := by
  classical
  have hcover : S ⊆ ⋃ x : X, ball x δ := by
    intro x hx
    exact mem_iUnion.2
      ⟨x, mem_ball_self hδ⟩
  obtain ⟨F, hF⟩ :=
    hS.elim_finite_subcover
      (fun x : X => ball x δ)
      (fun _ => isOpen_ball)
      hcover
  obtain ⟨n, c, hc⟩ :=
    approximation_enumerate_finset F
  refine ⟨n, c, ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := mem_iUnion.1 (hF hx)
  obtain ⟨hyF, hxy⟩ := mem_iUnion.1 hy
  obtain ⟨j, hj, heq⟩ := hc y hyF
  unfold allocatedBalls
  exact mem_iUnion.2
    ⟨j, mem_iUnion.2
      ⟨hj, by simpa only [heq] using hxy⟩⟩


/-- Symmetry transfers row integrability
    to every kernel column. -/
theorem approximation_column_integrable
    (μ : Measure X)
    (K : X → X → ℝ)
    (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ x, Integrable (K x) μ)
    (c : X) :
    Integrable (fun x => K x c) μ :=
  (hrow c).congr
    (Eventually.of_forall fun x => hsym c x)


/-- Single-cell approximation.

    Replacing the mass f μ restricted to E
    by a single atom at c incurs an L¹ error
    bounded by the mass of E times the
    uniform column-continuity bound. -/
theorem approximation_single_cell
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ x, Integrable (K x) μ)
    (f : X → ℝ)
    (hfm : Measurable f)
    (hf₀ : ∀ y, 0 ≤ f y)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hf : ∀ y, |f y| ≤ M)
    (E : Set X)
    (hE : MeasurableSet E)
    (c : X)
    {η : ℝ}
    (hη : 0 ≤ η)
    (hsmall : ∀ y ∈ E,
      (∫ x, |K x y - K x c| ∂μ) ≤ η) :
    (∫ x,
      |approximationOperatorOn μ K f E x -
        (∫ y in E, f y ∂μ) * K x c| ∂μ)
      ≤ η * (∫ y in E, f y ∂μ) := by
  let H : X × X → ℝ :=
    fun p => f p.1 * |K p.2 p.1 - K p.2 c|

  have hfi : Integrable f μ :=
    (integrable_const M).mono'
      hfm.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact hf y)

  have hHm : Measurable H := by
    dsimp [H]
    exact
      (hfm.comp measurable_fst).mul
        (((hK.comp
          (measurable_snd.prodMk measurable_fst)).sub
          (hK.comp
            (measurable_snd.prodMk
              measurable_const))).abs)

  have hcol (y : X) :
      Integrable (fun x => K x y) μ :=
    approximation_column_integrable
      μ K hsym hrow y

  have hHi (y : X) :
      Integrable (fun x => H (y, x)) μ := by
    exact
      (((hcol y).sub (hcol c)).abs.const_mul (f y))

  have hH₀ (y x : X) : 0 ≤ H (y, x) := by
    dsimp [H]
    exact mul_nonneg (hf₀ y) (abs_nonneg _)

  have hinner (y : X) (hy : y ∈ E) :
      (∫ x, H (y, x) ∂μ) ≤ η * f y := by
    change
      (∫ x, f y * |K x y - K x c| ∂μ) ≤ _
    rw [integral_const_mul]
    calc
      _ ≤ f y * η :=
        mul_le_mul_of_nonneg_left
          (hsmall y hy) (hf₀ y)
      _ = _ := mul_comm _ _

  have hprod :
      Integrable H ((μ.restrict E).prod μ) := by
    apply (integrable_prod_iff
      hHm.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall hHi, ?_⟩
    have hm :=
      hHm.norm.stronglyMeasurable.integral_prod_right'
        (ν := μ)
    refine
      (hfi.const_mul η).integrableOn.mono'
        hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hE]
      with y hy
    rw [Real.norm_eq_abs,
      abs_of_nonneg
        (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ = ∫ x, H (y, x) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          exact
            (Real.norm_eq_abs _).trans
              (abs_of_nonneg (hH₀ y x))
      _ ≤ η * f y := hinner y hy

  have hpoint (x : X) :
      |approximationOperatorOn μ K f E x -
        (∫ y in E, f y ∂μ) * K x c| ≤
        ∫ y in E, H (y, x) ∂μ := by
    have hrowf :=
      approximation_row_mul μ K hK
        hrow f hfm hf x
    have heq :
        (∫ y in E,
          (K x y - K x c) * f y ∂μ) =
        approximationOperatorOn μ K f E x -
          (∫ y in E, f y ∂μ) * K x c := by
      simp_rw [sub_mul]
      rw [integral_sub hrowf.integrableOn
        (hfi.const_mul (K x c)).integrableOn,
        integral_const_mul]
      unfold approximationOperatorOn
      ring
    rw [← heq]
    calc
      _ ≤ ∫ y in E,
          |(K x y - K x c) * f y| ∂μ :=
        abs_integral_le_integral_abs
      _ = _ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          dsimp [H]
          rw [abs_mul, abs_of_nonneg (hf₀ y),
            mul_comm]

  have houter :
      Integrable
        (fun x => ∫ y in E, H (y, x) ∂μ) μ :=
    hprod.swap.integral_prod_left

  have herrm :
      Measurable
        (fun x =>
          |approximationOperatorOn μ K f E x -
            (∫ y in E, f y ∂μ) * K x c|) := by
    have hcolmeas :
        Measurable (fun x : X => K x c) :=
      hK.comp (measurable_id.prodMk measurable_const)
    have hmul :
        Measurable
          (fun x : X =>
            (∫ y in E, f y ∂μ) * K x c) :=
      measurable_const.mul hcolmeas
    exact
      ((approximation_operator_measurable
        μ K hK f hfm E).sub hmul).abs

  have herri :
      Integrable
        (fun x =>
          |approximationOperatorOn μ K f E x -
            (∫ y in E, f y ∂μ) * K x c|) μ := by
    refine houter.mono'
      herrm.aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,
      abs_of_nonneg (abs_nonneg _)]
    exact hpoint x

  calc
    _ ≤ ∫ x, ∫ y in E, H (y, x) ∂μ ∂μ :=
      integral_mono herri houter hpoint
    _ = ∫ y in E, ∫ x, H (y, x) ∂μ ∂μ :=
      integral_integral_swap hprod.swap
    _ ≤ ∫ y in E, η * f y ∂μ := by
      apply setIntegral_mono_on
        hprod.integral_prod_left
        (hfi.const_mul η).integrableOn
        hE
      exact hinner
    _ = _ := integral_const_mul _ _


/-- Integrating over a measurable set of full
    measure is equivalent to integrating over
    the entire space. -/
theorem approximation_integral_full_measure
    (μ : Measure X)
    (Q : Set X)
    (hQ : MeasurableSet Q)
    (hnull : μ Qᶜ = 0)
    (g : X → ℝ)
    (hgi : Integrable g μ) :
    (∫ x in Q, g x ∂μ) =
      ∫ x, g x ∂μ := by
  have hz : μ.restrict Qᶜ = 0 :=
    Measure.restrict_eq_zero.mpr hnull
  rw [← integral_add_compl hQ hgi]
  rw [hz, integral_zero_measure, add_zero]


/-- Finite atomic approximation with exact
    conservation of mass.

    The atoms have nonnegative weights;
    zero weights may subsequently be removed
    before applying finite_atomic_weak_one. -/
theorem approximation_finite_atoms
    [Nonempty X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ x, Integrable (K x) μ)
    {B : ℝ}
    (hB : 0 ≤ B)
    (hbound : ∀ x, (∫ y, |K x y| ∂μ) ≤ B)
    (f : X → ℝ)
    (hfm : Measurable f)
    (hf₀ : ∀ y, 0 ≤ f y)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hf : ∀ y, |f y| ≤ M)
    (S : Set X)
    (hS : IsCompact S)
    (hsupp : μ Sᶜ = 0)
    {δ η : ℝ}
    (hδ : 0 < δ)
    (hη : 0 ≤ η)
    (hsmall : ∀ y z, dist y z ≤ δ →
      (∫ x, |K x y - K x z| ∂μ) ≤ η) :
    ∃ n : ℕ, ∃ c : ℕ → X, ∃ a : ℕ → ℝ,
      (∀ j < n, 0 ≤ a j) ∧
      (∑ j ∈ Finset.range n, a j) =
        (∫ y, f y ∂μ) ∧
      (∫ x,
        |(∫ y, K x y * f y ∂μ) -
          ∑ j ∈ Finset.range n,
            a j * K x (c j)| ∂μ)
        ≤ η * (∫ y, f y ∂μ) := by
  classical
  obtain ⟨n, c, hc⟩ :=
    approximation_compact_cover hS hδ

  let r : ℕ → ℝ := fun _ => δ
  let I := Finset.range n
  let Q := allocatedBalls c r n
  let E (j : ℕ) :=
    ball (c j) (r j) \ allocatedBalls c r j
  let a (j : ℕ) := ∫ y in E j, f y ∂μ

  have hQ : MeasurableSet Q :=
    measurableSet_allocatedBalls c r n

  have hE (j : ℕ) : MeasurableSet (E j) :=
    measurableSet_ball.diff
      (measurableSet_allocatedBalls c r j)

  have hQnull : μ Qᶜ = 0 := by
    apply le_antisymm _ bot_le
    calc
      μ Qᶜ ≤ μ Sᶜ :=
        measure_mono (fun x hx =>
          fun hs => hx (hc hs))
      _ = 0 := hsupp

  have hUnion :
      (⋃ j ∈ I, E j) = Q := by
    simpa only [I, E, Q, Finset.mem_range]
      using iUnion_allocatedCells c r n

  have hdis : Set.PairwiseDisjoint (↑I) E :=
    fun i _ j _ hij =>
      allocatedCells_pairwise c r hij

  have hfi : Integrable f μ :=
    (integrable_const M).mono'
      hfm.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact hf y)

  have ha (j : ℕ) : 0 ≤ a j :=
    integral_nonneg hf₀

  have hmass :
      (∑ j ∈ I, a j) = ∫ y, f y ∂μ := by
    calc
      _ = ∫ y in Q, f y ∂μ := by
        rw [← hUnion]
        exact
          (integral_biUnion_finset I
            (fun j _ => hE j) hdis
            (fun j _ => hfi.integrableOn)).symm
      _ = _ :=
        approximation_integral_full_measure
          μ Q hQ hQnull f hfi

  let V (j : ℕ) (x : X) :=
    approximationOperatorOn μ K f (E j) x

  let W (j : ℕ) (x : X) :=
    V j x - a j * K x (c j)

  have hVi (j : ℕ) :
      Integrable (V j) μ :=
    approximation_operator_integrable
      μ K hK hrow hB hbound
      f hfm hM hf (E j)

  have hUi (j : ℕ) :
      Integrable
        (fun x => a j * K x (c j)) μ :=
    (approximation_column_integrable
      μ K hsym hrow (c j)).const_mul (a j)

  have hWi (j : ℕ) : Integrable (W j) μ :=
    (hVi j).sub (hUi j)

  have hsum (x : X) :
      (∫ y, K x y * f y ∂μ) =
        ∑ j ∈ I, V j x := by
    have hi :=
      approximation_row_mul
        μ K hK hrow f hfm hf x
    calc
      _ = ∫ y in Q, K x y * f y ∂μ :=
        (approximation_integral_full_measure
          μ Q hQ hQnull _ hi).symm
      _ = _ := by
        rw [← hUnion]
        exact
          integral_biUnion_finset I
            (fun j _ => hE j) hdis
            (fun j _ => hi.integrableOn)

  have hcell (j : ℕ) :
      (∫ x, |W j x| ∂μ) ≤ η * a j := by
    apply approximation_single_cell
      μ K hK hsym hrow f hfm
      hf₀ hM hf (E j) (hE j)
      (c j) hη
    intro y hy
    apply hsmall
    have hy' : y ∈ ball (c j) δ := hy.1
    exact le_of_lt hy'

  have heq (x : X) :
      (∫ y, K x y * f y ∂μ) -
        ∑ j ∈ I, a j * K x (c j) =
          ∑ j ∈ I, W j x := by
    rw [hsum x]
    simp only [W, Finset.sum_sub_distrib]

  refine ⟨n, c, a,
    (fun j _ => ha j), hmass, ?_⟩

  change
    (∫ x,
      |(∫ y, K x y * f y ∂μ) -
        ∑ j ∈ I, a j * K x (c j)| ∂μ)
      ≤ _

  simp_rw [heq]

  calc
    _ ≤ ∫ x, ∑ j ∈ I, |W j x| ∂μ := by
      apply integral_mono
        (integrable_finsetSum I
          (fun j _ => hWi j)).abs
        (integrable_finsetSum I
          (fun j _ => (hWi j).abs))
      intro x
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ I, ∫ x, |W j x| ∂μ :=
      integral_finsetSum I
        (fun j _ => (hWi j).abs)
    _ ≤ ∑ j ∈ I, η * a j := by
      exact Finset.sum_le_sum
        (fun j _ => hcell j)
    _ = η * (∫ y, f y ∂μ) := by
      rw [← Finset.mul_sum, hmass]

end ApproximationCells

end Mazya60.Direct

#print axioms Mazya60.Direct.approximation_row_mul
#print axioms Mazya60.Direct.approximation_operator_measurable
#print axioms Mazya60.Direct.approximation_operator_integrable
#print axioms Mazya60.Direct.approximation_enumerate_finset
#print axioms Mazya60.Direct.approximation_compact_cover
#print axioms Mazya60.Direct.approximation_column_integrable
#print axioms Mazya60.Direct.approximation_single_cell
#print axioms Mazya60.Direct.approximation_integral_full_measure
#print axioms Mazya60.Direct.approximation_finite_atoms
