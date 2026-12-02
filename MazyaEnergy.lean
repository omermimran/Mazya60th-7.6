import Mathlib

/-!
# Mazya 60: indicator energy and BMO testing

Independent of MazyaNecessity.lean, so it can be checked separately.
The Hilbert-space vector `v E` models D(1_E μ) in H^{-2}.
`T E` models the measurable representative of T_μ(1_E).

No axioms or sorry are declared here. The final theorem is explicitly
conditional on a quantitative T(1) interface, not a proof of T(1).
The identification of these abstract objects with the Bessel kernel
and the tail estimate must still be formalized.
-/

open Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section
namespace Mazya60.Energy

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic indicator testing: ||v E||² ≤ J μ(E). -/
def IndicatorBound (μ : Measure X) (v : Set X → H) (J : ℝ) : Prop :=
  ∀ E : Set X, MeasurableSet E → ‖v E‖ ^ 2 ≤ J * μ.real E

/-- Polarized energy, represented by the set integral of T(1_E). -/
def Pairing (μ : Measure X) (v : Set X → H)
    (T : Set X → X → ℝ) : Prop :=
  ∀ E F : Set X, MeasurableSet E → MeasurableSet F →
    (∫ x in F, T E x ∂μ) = @inner ℝ H _ (v E) (v F)

/-- Cauchy--Schwarz converts diagonal testing to two-set testing. -/
theorem indicator_pair_bound (μ : Measure X) (v : Set X → H)
    {J : ℝ} (hJ : 0 ≤ J) (ht : IndicatorBound μ v J)
    {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    abs (@inner ℝ H _ (v E) (v F)) ≤ J * Real.sqrt (μ.real E) * Real.sqrt (μ.real F) := by
  have hmE : 0 ≤ μ.real E := ENNReal.toReal_nonneg
  have hmF : 0 ≤ μ.real F := ENNReal.toReal_nonneg
  have hE' : ‖v E‖ ≤ Real.sqrt (J * μ.real E) :=
    Real.le_sqrt_of_sq_le (ht E hE)
  have hF' : ‖v F‖ ≤ Real.sqrt (J * μ.real F) :=
    Real.le_sqrt_of_sq_le (ht F hF)
  calc
    abs (@inner ℝ H _ (v E) (v F)) ≤ ‖v E‖ * ‖v F‖ := abs_real_inner_le_norm _ _
    _ ≤ Real.sqrt (J * μ.real E) * Real.sqrt (J * μ.real F) :=
      mul_le_mul hE' hF' (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = J * Real.sqrt (μ.real E) * Real.sqrt (μ.real F) := by
      rw [Real.sqrt_mul hJ, Real.sqrt_mul hJ]
      calc
        (Real.sqrt J * Real.sqrt (μ.real E)) *
            (Real.sqrt J * Real.sqrt (μ.real F)) =
            (Real.sqrt J * Real.sqrt J) * Real.sqrt (μ.real E) *
              Real.sqrt (μ.real F) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hJ]

/-- A coarser version useful for sign sets contained in a larger set. -/
theorem indicator_pair_bound_subset (μ : Measure X) [IsFiniteMeasure μ]
    (v : Set X → H) {J : ℝ} (hJ : 0 ≤ J)
    (ht : IndicatorBound μ v J)
    {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hsub : F ⊆ E) :
    abs (@inner ℝ H _ (v E) (v F)) ≤ J * μ.real E := by
  have hm : μ.real F ≤ μ.real E :=
    ENNReal.toReal_mono (measure_ne_top μ E) (measure_mono hsub)
  calc
    abs (@inner ℝ H _ (v E) (v F)) ≤ J * Real.sqrt (μ.real E) * Real.sqrt (μ.real F) :=
      indicator_pair_bound μ v hJ ht hE hF
    _ ≤ J * Real.sqrt (μ.real E) * Real.sqrt (μ.real E) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by positivity)
    _ = J * μ.real E := by
      have hmE : 0 ≤ μ.real E := ENNReal.toReal_nonneg
      have hs : Real.sqrt (μ.real E) * Real.sqrt (μ.real E) = μ.real E :=
        Real.mul_self_sqrt hmE
      rw [mul_assoc, hs]

/-- The crucial local L¹ testing estimate. We use constant 2 rather
    than sqrt(2), which is immaterial for the T(1) argument. -/
theorem local_L1_testing (μ : Measure X) [IsFiniteMeasure μ]
    (v : Set X → H) (T : Set X → X → ℝ)
    {J : ℝ} (hJ : 0 ≤ J) (ht : IndicatorBound μ v J)
    (hp : Pairing μ v T)
    {Q E : Set X} (hQ : MeasurableSet Q) (hE : MeasurableSet E)
    (hsub : Q ⊆ E) (hTm : Measurable (T E))
    (hTi : IntegrableOn (T E) Q μ) :
    (∫ x in Q, |T E x| ∂μ) ≤ 2 * J * μ.real E := by
  let P : Set X := {x | 0 ≤ T E x}
  let N : Set X := {x | T E x ≤ 0}
  have hP : MeasurableSet P := measurableSet_le measurable_const hTm
  have hN : MeasurableSet N := measurableSet_le hTm measurable_const
  have hp' : |∫ x in P ∩ Q, T E x ∂μ| ≤ J * μ.real E := by
    change abs (∫ x in P ∩ Q, T E x ∂μ) ≤ J * μ.real E
    rw [hp E (P ∩ Q) hE (hP.inter hQ)]
    exact indicator_pair_bound_subset μ v hJ ht hE (hP.inter hQ)
      (fun _ hx => hsub hx.2)
  have hn' : |∫ x in N ∩ Q, T E x ∂μ| ≤ J * μ.real E := by
    change abs (∫ x in N ∩ Q, T E x ∂μ) ≤ J * μ.real E
    rw [hp E (N ∩ Q) hE (hN.inter hQ)]
    exact indicator_pair_bound_subset μ v hJ ht hE (hN.inter hQ)
      (fun _ hx => hsub hx.2)
  have hsplit : (∫ x in Q, |T E x| ∂μ) =
      (∫ x in P ∩ Q, T E x ∂μ) - (∫ x in N ∩ Q, T E x ∂μ) := by
    have hh := integral_norm_eq_pos_sub_neg hTi
    change (∫ x, ‖T E x‖ ∂(μ.restrict Q)) =
      (∫ x, T E x ∂((μ.restrict Q).restrict P)) -
      (∫ x, T E x ∂((μ.restrict Q).restrict N)) at hh
    rw [Measure.restrict_restrict hP, Measure.restrict_restrict hN] at hh
    simpa only [Real.norm_eq_abs] using hh
  rw [hsplit]
  have h1 := (abs_le.mp hp').2
  have h2 := (abs_le.mp hn').1
  linarith

/-- Abstract quantitative weak boundedness on every measurable cube. -/
theorem weak_boundedness (μ : Measure X) (v : Set X → H)
    (T : Set X → X → ℝ) {J : ℝ}
    (ht : IndicatorBound μ v J) (hp : Pairing μ v T)
    {Q : Set X} (hQ : MeasurableSet Q) :
    |∫ x in Q, T Q x ∂μ| ≤ J * μ.real Q := by
  rw [hp Q Q hQ hQ]
  exact (abs_real_inner_le_norm (v Q) (v Q)).trans (by
    simpa only [pow_two] using ht Q hQ)

/-- Combine the proved local testing bound with an assumed far-field
    oscillation bound (to be proved separately from the kernel estimates). -/
theorem bmo_of_tail (μ : Measure X) [IsFiniteMeasure μ]
    (v : Set X → H) (T : Set X → X → ℝ)
    {J B : ℝ} (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (ht : IndicatorBound μ v J) (hp : Pairing μ v T)
    {Q E : Set X} (hQ : MeasurableSet Q) (hE : MeasurableSet E)
    (hsub : Q ⊆ E) (hTm : Measurable (T E))
    (hTi : IntegrableOn (T E) Q μ)
    (g : X → ℝ) (c : ℝ) (hgi : IntegrableOn g Q μ)
    (hfar : ∀ x ∈ Q, |g x| ≤ B)
    (hdecomp : ∀ x ∈ Q, T Set.univ x - c = T E x + g x) :
    (∫ x in Q, |T Set.univ x - c| ∂μ) ≤ (2 * J + B) * μ.real E := by
  have hl := local_L1_testing μ v T hJ ht hp hQ hE hsub hTm hTi
  have hconst : IntegrableOn (fun _ : X => B) Q μ := integrable_const B
  have hg : (∫ x in Q, |g x| ∂μ) ≤ B * μ.real Q := by
    have hh := setIntegral_mono_on hgi.abs hconst hQ hfar
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hh
  have hsplit : (∫ x in Q, |T Set.univ x - c| ∂μ) =
      ∫ x in Q, |T E x + g x| ∂μ := by
    apply setIntegral_congr_fun hQ
    intro x hx
    change |T Set.univ x - c| = |T E x + g x|
    rw [hdecomp x hx]
  rw [hsplit]
  have hi : (∫ x in Q, |T E x + g x| ∂μ) ≤
      ∫ x in Q, (|T E x| + |g x|) ∂μ := by
    apply setIntegral_mono_on (hTi.add hgi).abs (hTi.abs.add hgi.abs) hQ
    intro x _
    exact abs_add_le _ _
  have hm : μ.real Q ≤ μ.real E :=
    ENNReal.toReal_mono (measure_ne_top μ E) (measure_mono hsub)
  calc
    (∫ x in Q, |T E x + g x| ∂μ) ≤
        ∫ x in Q, (|T E x| + |g x|) ∂μ := hi
    _ = (∫ x in Q, |T E x| ∂μ) + ∫ x in Q, |g x| ∂μ :=
      integral_add hTi.abs hgi.abs
    _ ≤ 2 * J * μ.real E + B * μ.real Q := add_le_add hl hg
    _ ≤ 2 * J * μ.real E + B * μ.real E :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hm hB)
    _ = (2 * J + B) * μ.real E := by ring

/-- A conditional final assembly, with T(1) supplied as a hypothesis.
    `Cube` indexes cubes, `Q` and `bigQ` give their sets. The parameter
    `hT1` must be justified by the actual quantitative theorem after
    proving all geometric/kernel/operator hypotheses. This is only its
    consequence for the particular operator, not a formal NTV theorem. -/
theorem energy_bound_conditional_T1
    {Cube V : Type*} (μ : Measure X) [IsFiniteMeasure μ]
    (v : Set X → H) (T : Set X → X → ℝ)
    (Q bigQ : Cube → Set X) (epsilon normSq : V → ℝ)
    {J B C : ℝ} (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (ht : IndicatorBound μ v J) (hp : Pairing μ v T)
    (hQ : ∀ q, MeasurableSet (Q q))
    (hbig : ∀ q, MeasurableSet (bigQ q))
    (hsub : ∀ q, Q q ⊆ bigQ q)
    (hTm : ∀ q, Measurable (T (bigQ q)))
    (hTi : ∀ q, IntegrableOn (T (bigQ q)) (Q q) μ)
    (g : Cube → X → ℝ) (c : Cube → ℝ)
    (hgi : ∀ q, IntegrableOn (g q) (Q q) μ)
    (hfar : ∀ q x, x ∈ Q q → |g q x| ≤ B)
    (hdecomp : ∀ q x, x ∈ Q q →
      T Set.univ x - c q = T (bigQ q) x + g q x)
    (hT1 :
      (∀ q, |∫ x in Q q, T (Q q) x ∂μ| ≤ J * μ.real (Q q)) →
      (∀ q, ∃ b : ℝ, (∫ x in Q q, |T Set.univ x - b| ∂μ) ≤
        (2 * J + B) * μ.real (bigQ q)) →
      ∀ f : V, epsilon f ≤ C * normSq f) :
    ∀ f : V, epsilon f ≤ C * normSq f := by
  apply hT1
  · intro q
    exact weak_boundedness μ v T ht hp (hQ q)
  · intro q
    refine ⟨c q, ?_⟩
    exact bmo_of_tail μ v T hJ hB ht hp (hQ q) (hbig q) (hsub q)
      (hTm q) (hTi q) (g q) (c q) (hgi q) (hfar q) (hdecomp q)

end Mazya60.Energy

#print axioms Mazya60.Energy.indicator_pair_bound
#print axioms Mazya60.Energy.local_L1_testing
#print axioms Mazya60.Energy.bmo_of_tail
#print axioms Mazya60.Energy.energy_bound_conditional_T1
