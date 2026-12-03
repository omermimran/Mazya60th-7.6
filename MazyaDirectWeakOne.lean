
import Mathlib
import MazyaDirectApproximationCells

open Set Metric MeasureTheory Filter
open scoped ENNReal BigOperators Topology

noncomputable section

namespace Mazya60.Direct

section PositiveAtoms

variable {X : Type*}

/-- Remove zero-weight atoms without changing either
    the total mass or the associated kernel sum. -/
theorem approximation_remove_zero_weights
    (c : ℕ → X) (a : ℕ → ℝ) (n : ℕ)
    (ha : ∀ j < n, 0 ≤ a j)
    (K : X → X → ℝ) :
    ∃ m : ℕ, ∃ b : ℕ → ℝ, ∃ e : ℕ → X,
      (∀ j < m, 0 < b j) ∧
      (∑ j ∈ Finset.range m, b j) =
        (∑ j ∈ Finset.range n, a j) ∧
      ∀ x,
        (∑ j ∈ Finset.range m, b j * K x (e j)) =
          (∑ j ∈ Finset.range n, a j * K x (c j)) := by
  classical
  induction n with
  | zero =>
      exact ⟨0, a, c, by simp, by simp, by simp⟩
  | succ n ih =>
      obtain ⟨m, b, e, hb, hmass, hsum⟩ :=
        ih (fun j hj => ha j (Nat.lt_succ_of_lt hj))
      have hn : 0 ≤ a n :=
        ha n (Nat.lt_succ_self n)
      by_cases hz : a n = 0
      · refine ⟨m, b, e, hb, ?_, ?_⟩
        · rw [Finset.sum_range_succ, hz, add_zero]
          exact hmass
        · intro x
          rw [Finset.sum_range_succ, hz,
            zero_mul, add_zero]
          exact hsum x
      · let b' := Function.update b m (a n)
        let e' := Function.update e m (c n)
        have hbp (j : ℕ) (hj : j < m) :
            b' j = b j := by
          simp [b', ne_of_lt hj]
        have hep (j : ℕ) (hj : j < m) :
            e' j = e j := by
          simp [e', ne_of_lt hj]
        have hbl : b' m = a n := by
          simp [b']
        have hel : e' m = c n := by
          simp [e']
        refine ⟨m+1, b', e', ?_, ?_, ?_⟩
        · intro j hj
          by_cases hjm : j = m
          · subst j
            rw [hbl]
            exact lt_of_le_of_ne hn (Ne.symm hz)
          · have hj' : j < m := by omega
            rw [hbp j hj']
            exact hb j hj'
        · rw [Finset.sum_range_succ,
            Finset.sum_range_succ, hbl]
          congr 1
          calc
            _ = ∑ j ∈ Finset.range m, b j := by
              apply Finset.sum_congr rfl
              intro j hj
              exact hbp j (Finset.mem_range.mp hj)
            _ = _ := hmass
        · intro x
          rw [Finset.sum_range_succ,
            Finset.sum_range_succ, hbl, hel]
          congr 1
          calc
            _ = ∑ j ∈ Finset.range m,
                  b j * K x (e j) := by
              apply Finset.sum_congr rfl
              intro j hj
              rw [hbp j (Finset.mem_range.mp hj),
                hep j (Finset.mem_range.mp hj)]
            _ = _ := hsum x

end PositiveAtoms


section AtomicTransfer

variable {X : Type*}
  [MetricSpace X]
  [SecondCountableTopology X]
  [MeasurableSpace X]
  [BorelSpace X]

/-- The explicit constant from the finite-atomic
    weak-type theorem. -/
def atomicWeakConstant
    (d : ℕ) (C G D₀ D₁ : ℝ) : ℝ :=
  (3 + 2*C*G*(2:ℝ)^d) *
    (2*(D₀ + D₁ + C*G*(3:ℝ)^d) + 2)


theorem atomicWeakConstant_nonneg
    (d : ℕ)
    {C G D₀ D₁ : ℝ}
    (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) :
    0 ≤ atomicWeakConstant d C G D₀ D₁ := by
  unfold atomicWeakConstant
  positivity


/-- Extend the finite-atomic weak-type estimate
    from positive weights to nonnegative weights. -/
theorem finite_atomic_weak_one_nonnegative
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ x, Integrable (K x) μ)
    (d : ℕ)
    {B C G D₀ D₁ : ℝ}
    (hB : 0 ≤ B)
    (hC : 0 ≤ C)
    (hG : 0 ≤ G)
    (hD₀ : 0 ≤ D₀)
    (hD₁ : 0 ≤ D₁)
    (hbound : ∀ x,
      (∫ y, |K x y| ∂μ) ≤ B)
    (hsphere : ∀ x r,
      μ (Metric.sphere x r) = 0)
    (hgrowth : ∀ x s, 0 < s →
      μ.real (Metric.ball x s) ≤ G * s^d)
    (hsize : ∀ x y, y ≠ x →
      |K x y| ≤ C / (dist y x)^d)
    (hreg : ∀ x z y, y ≠ x →
      dist x z ≤ dist x y / 2 →
      |K x y - K z y| ≤
        C * dist x z / (dist x y)^(d+1))
    (hCotlar : ∀ E F,
      MeasurableSet E → MeasurableSet F →
      (∫ x in E,
        (⨆ s : {s : ℝ // 0 < s},
          ENNReal.ofReal
            |truncatedIndicator μ K F s.val x|).toReal
          ∂μ) ≤
        D₀ * μ.real E +
          D₁ * Real.sqrt (μ.real E * μ.real F))
    (c : ℕ → X) (a : ℕ → ℝ) (n : ℕ)
    (ha : ∀ j < n, 0 ≤ a j)
    {s : ℝ} (hs : 0 < s) :
    μ.real {x |
      s < |∑ j ∈ Finset.range n,
        a j * K x (c j)|} ≤
      atomicWeakConstant d C G D₀ D₁ *
        (∑ j ∈ Finset.range n, a j) / s := by
  obtain ⟨m, b, e, hb, hmass, hsum⟩ :=
    approximation_remove_zero_weights c a n ha K
  have hw :=
    finite_atomic_weak_one μ K hK hsym hrow d
      hB hC hG hD₀ hD₁ hbound
      hsphere hgrowth hsize hreg hCotlar
      e b m hb hs
  rw [hmass] at hw
  simp_rw [hsum] at hw
  simpa only [atomicWeakConstant] using hw


/-- Transfer the atomic weak-type estimate to bounded
    nonnegative measurable functions using finite
    mass-preserving approximations.

    The uniform column continuity is an explicit
    hypothesis here and is discharged below for
    bounded-density Euclidean measures. -/
theorem weak_one_of_atomic_approximation
    [Nonempty X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ x, Integrable (K x) μ)
    {B A : ℝ}
    (hB : 0 ≤ B)
    (hbound : ∀ x,
      (∫ y, |K x y| ∂μ) ≤ B)
    (S : Set X) (hS : IsCompact S)
    (hsupp : μ Sᶜ = 0)
    (huniform : ∀ η > 0,
      ∃ δ > 0, ∀ y z, dist y z ≤ δ →
        (∫ x, |K x y - K x z| ∂μ) ≤ η)
    (hatomic : ∀ (n : ℕ) (c : ℕ → X)
      (a : ℕ → ℝ),
      (∀ j < n, 0 ≤ a j) →
      ∀ s > 0,
        μ.real {x |
          s < |∑ j ∈ Finset.range n,
            a j * K x (c j)|} ≤
          A * (∑ j ∈ Finset.range n, a j) / s)
    (f : X → ℝ)
    (hfm : Measurable f)
    (hf₀ : ∀ y, 0 ≤ f y)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hf : ∀ y, |f y| ≤ M)
    {t : ℝ} (ht : 0 < t) :
    μ.real {x |
      t < |∫ y, K x y * f y ∂μ|} ≤
      2 * A * (∫ y, f y ∂μ) / t := by
  let T : X → ℝ :=
    fun x => ∫ y, K x y * f y ∂μ
  let mass : ℝ := ∫ y, f y ∂μ

  have hm : 0 ≤ mass :=
    integral_nonneg hf₀

  have hTeq :
      approximationOperatorOn μ K f univ = T := by
    funext x
    change (∫ y in (univ : Set X), K x y * f y ∂μ) =
      ∫ y, K x y * f y ∂μ
    rw [Measure.restrict_univ]

  have hTm : Measurable T := by
    rw [← hTeq]
    exact approximation_operator_measurable
      μ K hK f hfm univ

  have hTi : Integrable T μ := by
    rw [← hTeq]
    exact approximation_operator_integrable
      μ K hK hrow hB hbound
      f hfm hM hf univ

  change μ.real {x | t < |T x|} ≤
    2 * A * mass / t

  apply approximation_weak_one_transfer
    μ T hTm hTi (A := A) (m := mass) _ ht

  intro ε hε

  let η := ε / (mass + 1)

  have hη : 0 < η := by
    dsimp [η]
    positivity

  obtain ⟨δ, hδ, hsmall⟩ :=
    huniform η hη

  obtain ⟨n, c, a, ha, hmass, herr⟩ :=
    approximation_finite_atoms
      μ K hK hsym hrow hB hbound
      f hfm hf₀ hM hf S hS hsupp
      hδ hη.le hsmall

  let U : X → ℝ :=
    fun x => ∑ j ∈ Finset.range n,
      a j * K x (c j)

  have hUm : Measurable U := by
    unfold U
    apply Finset.measurable_sum
    intro j hj
    exact measurable_const.mul
      (hK.comp
        (measurable_id.prodMk measurable_const))

  have hUi : Integrable U μ := by
    unfold U
    apply integrable_finsetSum
    intro j hj
    exact
      (approximation_column_integrable
        μ K hsym hrow (c j)).const_mul (a j)

  have heta : η * mass < ε := by
    dsimp [η]
    have hp : 0 < mass + 1 := by positivity
    calc
      ε / (mass + 1) * mass =
          (ε * mass) / (mass + 1) := by ring
      _ < ε := by
        apply (div_lt_iff₀ hp).mpr
        nlinarith

  refine ⟨U, hUm, hUi, ?_, ?_⟩
  · change (∫ x, |T x - U x| ∂μ) <
      ε
    exact herr.trans_lt heta
  · intro s hs
    change μ.real {x |
      s < |∑ j ∈ Finset.range n,
        a j * K x (c j)|} ≤
        A * mass / s
    rw [← show
      (∑ j ∈ Finset.range n, a j) = mass
      from hmass]
    exact hatomic n c a ha s hs

end AtomicTransfer


section ConcreteWeakOne

/-- Coefficient of the local-mass term in the
    integrated Cotlar inequality. -/
def directCotlarConstant₀
    (d : ℕ) (C G J : ℝ) : ℝ :=
  C * ((4 * (5:ℝ)^d) * G) +
    2 * C * G * (2:ℝ)^d +
    J * Real.sqrt (2 * (5:ℝ)^d)


/-- Coefficient of the geometric-mean term in
    the integrated Cotlar inequality. -/
def directCotlarConstant₁
    (d : ℕ) (J : ℝ) : ℝ :=
  32 * (5:ℝ)^d * J


/-- Final weak-type constant for nonnegative
    bounded measurable inputs. -/
def directWeakOneConstant
    (d : ℕ) (C G J : ℝ) : ℝ :=
  2 * atomicWeakConstant d C G
    (directCotlarConstant₀ d C G J)
    (directCotlarConstant₁ d J)


/-- Concrete weak type (1,1) for nonnegative
    bounded inputs and bounded-density measures.

    The density bound is used only to justify
    integrability and atomic approximation.
    It does not enter directWeakOneConstant. -/
theorem weak_one_bounded_density_nonnegative
    {N d : ℕ}
    (hd₀ : 0 < d) (hd : d < N)
    (μ : Measure (EuclideanSpace ℝ (Fin N)))
    [IsFiniteMeasure μ]
    (K : EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin N) → ℝ)
    (hK : Measurable (Function.uncurry K))
    {G C J B : ℝ}
    (hG : 0 ≤ G)
    (hC : 0 ≤ C)
    (hJ : 0 ≤ J)
    (hB : 0 ≤ B)
    (hμ : μ ≤ ENNReal.ofReal B • volume)
    (hsym : ∀ x y, K x y = K y x)
    (hzero : ∀ x, K x x = 0)
    (hgrowth : ∀ x s, 0 < s →
      μ.real (ball x s) ≤ G * s^d)
    (hsize : ∀ x y, y ≠ x →
      |K x y| ≤ C / (dist y x)^d)
    (hreg : ∀ x z y, y ≠ x →
      dist x z ≤ dist x y / 2 →
      |K x y - K z y| ≤
        C * dist x z / (dist x y)^(d+1))
    (hpos : ∀ f :
      EuclideanSpace ℝ (Fin N) → ℝ,
      Measurable f →
      (∃ b : ℝ, ∀ x, |f x| ≤ b) →
      0 ≤ ∫ x,
        f x * (∫ y, K x y * f y ∂μ) ∂μ)
    (hdiag : ∀ S, MeasurableSet S →
      (∫ x in S,
        indicatorIntegral μ K S x ∂μ) ≤
        J * μ.real S)
    (S : Set (EuclideanSpace ℝ (Fin N)))
    (hS : IsCompact S)
    (hsupp : μ Sᶜ = 0)
    (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (hfm : Measurable f)
    (hf₀ : ∀ y, 0 ≤ f y)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hf : ∀ y, |f y| ≤ M)
    {t : ℝ} (ht : 0 < t) :
    μ.real {x |
      t < |∫ y, K x y * f y ∂μ|} ≤
      directWeakOneConstant d C G J *
        (∫ y, f y ∂μ) / t := by
  let V := EuclideanSpace ℝ (Fin N)

  let _ : Nontrivial V :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (by simpa [V] using Nat.zero_lt_of_lt hd)

  have hsz (x y : V) :
      |K x y| ≤ C / (dist y x)^d := by
    by_cases h : y = x
    · subst y
      rw [hzero, abs_zero]
      positivity
    · exact hsize x y h

  obtain ⟨B₀, hB₀, hrows⟩ :=
    bounded_density_kernel_rows hd μ B C
      hB hC hμ K hK hsz

  have hrow (x : V) :=
    (hrows x).1

  have hbound (x : V) :=
    (hrows x).2

  have hsphere (x : V) (r : ℝ) :
      μ (sphere x r) = 0 := by
    apply le_antisymm _ bot_le
    calc
      μ (sphere x r) ≤
          (ENNReal.ofReal B • volume)
            (sphere x r) :=
        hμ _
      _ = 0 := by
        rw [Measure.smul_apply,
          Measure.addHaar_sphere
            (volume : Measure V) x r]
        simp

  let D₀ := directCotlarConstant₀ d C G J
  let D₁ := directCotlarConstant₁ d J

  have hD₀ : 0 ≤ D₀ := by
    dsimp [D₀, directCotlarConstant₀]
    positivity

  have hD₁ : 0 ≤ D₁ := by
    dsimp [D₁, directCotlarConstant₁]
    positivity

  have hCotlar :
      ∀ E F : Set V,
        MeasurableSet E → MeasurableSet F →
        (∫ x in E,
          (⨆ s : {s : ℝ // 0 < s},
            ENNReal.ofReal
              |truncatedIndicator μ K F s.val x|).toReal
            ∂μ) ≤
          D₀ * μ.real E +
            D₁ * Real.sqrt (μ.real E * μ.real F) := by
    intro E F hE hF
    have hh :=
      cotlar_bounded_density hd μ K hK
        hG hC hJ hB hμ hsym hzero
        hgrowth hsize hreg hpos hdiag
        E F hE hF
    have hEm : 0 ≤ μ.real E :=
      ENNReal.toReal_nonneg
    have hFm : 0 ≤ μ.real F :=
      ENNReal.toReal_nonneg
    rw [Real.sqrt_mul hEm]
    dsimp [D₀, D₁,
      directCotlarConstant₀,
      directCotlarConstant₁]
    convert hh using 1 <;> ring

  have huniform :
      ∀ η > 0,
        ∃ δ > 0, ∀ y z : V,
          dist y z ≤ δ →
          (∫ x, |K x y - K x z| ∂μ) ≤ η := by
    intro η hη
    obtain ⟨δ, hδ, hh⟩ :=
      approximation_kernel_L1_uniform
        hd₀ hd μ K hB hC hμ
        hsym hrow hsz hreg hη
    exact ⟨δ, hδ, fun y z hyz =>
      (hh y z hyz).le⟩

  have hatomic :
      ∀ (n : ℕ) (c : ℕ → V)
        (a : ℕ → ℝ),
        (∀ j < n, 0 ≤ a j) →
        ∀ s > 0,
          μ.real {x |
            s < |∑ j ∈ Finset.range n,
              a j * K x (c j)|} ≤
            atomicWeakConstant d C G D₀ D₁ *
              (∑ j ∈ Finset.range n, a j) / s := by
    intro n c a ha s hs
    exact
      finite_atomic_weak_one_nonnegative
        μ K hK hsym hrow d
        hB₀ hC hG hD₀ hD₁ hbound
        hsphere hgrowth hsize hreg hCotlar
        c a n ha hs

  have hh :=
    weak_one_of_atomic_approximation
      μ K hK hsym hrow hB₀ hbound
      S hS hsupp huniform hatomic
      f hfm hf₀ hM hf ht

  simpa only [directWeakOneConstant, D₀, D₁]
    using hh

end ConcreteWeakOne

end Mazya60.Direct

#print axioms Mazya60.Direct.approximation_remove_zero_weights
#print axioms Mazya60.Direct.atomicWeakConstant_nonneg
#print axioms Mazya60.Direct.finite_atomic_weak_one_nonnegative
#print axioms Mazya60.Direct.weak_one_of_atomic_approximation
#print axioms Mazya60.Direct.weak_one_bounded_density_nonnegative
