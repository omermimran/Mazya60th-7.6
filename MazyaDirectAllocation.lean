import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! Ball allocation for the finite atomic replacement in Section 3.3. -/
open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section

namespace Mazya60.Direct

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Any strictly intermediate mass is realized by the portion of a ball
outside a previously allocated measurable set. -/
theorem exists_ball_diff_mass (μ : Measure X) [IsFiniteMeasure μ]
    (hsphere : ∀ x r, μ (sphere x r) = 0) (x : X)
    {S : Set X} {m : ℝ}
    (hm : 0 < m) (hm' : m < μ.real Sᶜ) :
    ∃ r > 0, μ.real (ball x r \ S) = m := by
  let ν := μ.restrict Sᶜ
  have hball (r : ℝ) : ν (ball x r) = μ (ball x r \ S) :=
    Measure.restrict_apply measurableSet_ball
  have hνm : m < ν.real univ := by
    simpa [measureReal_def, ν, Measure.restrict_apply MeasurableSet.univ] using hm'
  have hu : ν univ = ⨆ n : ℕ, ν (ball x n) := by
    rw [← iUnion_ball_nat x, Monotone.measure_iUnion]
    exact fun i j hij => ball_subset_ball (by exact_mod_cast hij)
  have hlt : ENNReal.ofReal m < ν univ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν univ)]
    exact (ENNReal.ofReal_lt_ofReal_iff (hm.trans hνm)).2 hνm
  rw [hu, lt_iSup_iff] at hlt
  obtain ⟨n, hn⟩ := hlt
  have hnm : m < ν.real (ball x n) := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top ν _)).2 hn
    simpa [measureReal_def, ENNReal.toReal_ofReal hm.le] using h
  let η := ν.map (fun y => dist y x)
  have hd : Measurable (fun y : X => dist y x) := (continuous_id.dist continuous_const).measurable
  let _ : IsFiniteMeasure η := Measure.isFiniteMeasure_map ν _
  let _ : NullSingletonClass η := ⟨fun s => by
    rw [Measure.map_apply hd (measurableSet_singleton _)]
    change ν (sphere x s) = 0
    exact le_antisymm ((Measure.restrict_le_self : ν ≤ μ) _ |>.trans_eq (hsphere x s)) bot_le⟩
  have hmass (r : ℝ) : η.real (Iio r) = ν.real (ball x r) := by
    simp only [measureReal_def, η, Measure.map_apply hd measurableSet_Iio]
    rfl
  have hcont : ContinuousOn (fun r : ℝ => ν.real (ball x r)) (Icc 0 (n : ℝ)) := by
    have hi : Integrable (fun _ : ℝ => (1 : ℝ)) η := integrable_const _
    refine hi.integrableOn.continuousOn_Iic_primitive_Iio.mono
      (show Icc 0 (n : ℝ) ⊆ Iic n from fun _ hr => hr.2) |>.congr ?_
    intro r _
    simp [hmass]
  have hzero : ν.real (ball x 0) = 0 := by simp
  have hv := intermediate_value_Icc (Nat.cast_nonneg n) hcont
    (show m ∈ Icc (ν.real (ball x 0)) (ν.real (ball x n)) from ⟨by simpa only [hzero] using hm.le, hnm.le⟩)
  obtain ⟨r, hr, heq⟩ := hv
  have hpos : 0 < r := by
    by_contra! h
    simp [ball_eq_empty.2 h] at heq
    linarith
  exact ⟨r, hpos, by simpa only [measureReal_def, hball] using heq⟩

/-- A density relative to Lebesgue measure has null spheres in positive dimension. -/
theorem density_sphere_null {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (w : V → ℝ≥0∞) (x : V) (r : ℝ) :
    μ.withDensity w (sphere x r) = 0 :=
  withDensity_absolutelyContinuous μ w (Measure.addHaar_sphere μ x r)

/-- Union of the balls allocated at the first `n` indices. -/
def allocatedBalls (c : ℕ → X) (r : ℕ → ℝ) (n : ℕ) : Set X :=
  ⋃ j : ℕ, ⋃ _ : j < n, ball (c j) (r j)

theorem measurableSet_allocatedBalls (c : ℕ → X) (r : ℕ → ℝ) (n : ℕ) :
    MeasurableSet (allocatedBalls c r n) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_ball

private theorem allocatedBalls_succ (c : ℕ → X) (r : ℕ → ℝ) (n : ℕ) :
    allocatedBalls c r (n+1) = allocatedBalls c r n ∪ ball (c n) (r n) := by
  ext x
  simp only [allocatedBalls, mem_iUnion, mem_union]
  constructor
  · rintro ⟨j, hj, h⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
    · exact Or.inl ⟨j, hj', h⟩
    · exact Or.inr h
  · rintro (⟨j, hj, h⟩ | h)
    · exact ⟨j, Nat.lt_succ_of_lt hj, h⟩
    · exact ⟨n, Nat.lt_succ_self _, h⟩

private theorem allocatedBalls_update_lt (c : ℕ → X) (r : ℕ → ℝ)
    {j n : ℕ} (h : j ≤ n) (s : ℝ) :
    allocatedBalls c (Function.update r n s) j = allocatedBalls c r j := by
  unfold allocatedBalls
  congr 1
  funext k
  congr 1
  funext hk
  rw [Function.update_of_ne (ne_of_lt (hk.trans_le h))]

/-- Every allocated cell is disjoint from every other allocated cell. -/
theorem allocatedCells_pairwise (c : ℕ → X) (r : ℕ → ℝ) :
    Pairwise (fun i j => Disjoint
      (ball (c i) (r i) \ allocatedBalls c r i)
      (ball (c j) (r j) \ allocatedBalls c r j)) := by
  have h {i j : ℕ} (hij : i < j) :
      Disjoint (ball (c i) (r i) \ allocatedBalls c r i)
        (ball (c j) (r j) \ allocatedBalls c r j) := by
    refine Set.disjoint_left.2 fun x hxi hxj => hxj.2 ?_
    exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hij, hxi.1⟩⟩
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim h (fun hji => (h hji).symm)

/-- Removing previously allocated balls changes the cells but preserves
their combined union. -/
theorem iUnion_allocatedCells (c : ℕ → X) (r : ℕ → ℝ) (n : ℕ) :
    (⋃ j : ℕ, ⋃ _ : j < n, ball (c j) (r j) \ allocatedBalls c r j) =
      allocatedBalls c r n := by
  classical
  ext x
  simp only [allocatedBalls, mem_iUnion, mem_sdiff]
  constructor
  · rintro ⟨j, hj, hx, _⟩
    exact ⟨j, hj, hx⟩
  · rintro ⟨j, hj, hx⟩
    have hex : ∃ i, x ∈ ball (c i) (r i) := ⟨j, hx⟩
    refine ⟨Nat.find hex, (Nat.find_min' hex hx).trans_lt hj, Nat.find_spec hex, ?_⟩
    rintro ⟨i, hi, hxi⟩
    exact Nat.find_min hex hi hxi

/-- Allocate a finite list of prescribed masses in order. Each difference is
disjoint from all preceding balls and the union has the sum of the prescribed masses. -/
theorem exists_allocatedBalls (μ : Measure X) [IsFiniteMeasure μ]
    (hsphere : ∀ x r, μ (sphere x r) = 0)
    (c : ℕ → X) (a : ℕ → ℝ) (n : ℕ)
    (ha : ∀ j < n, 0 < a j)
    (ht : (∑ j ∈ Finset.range n, a j) < μ.real univ) :
    ∃ r : ℕ → ℝ,
      (∀ j < n, 0 < r j ∧
        μ.real (ball (c j) (r j) \ allocatedBalls c r j) = a j) ∧
      μ.real (allocatedBalls c r n) = ∑ j ∈ Finset.range n, a j := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0, by simp, by simp [allocatedBalls]⟩
  | succ n ih =>
    have han := ha n (Nat.lt_succ_self _)
    rw [Finset.sum_range_succ] at ht
    obtain ⟨r, hr, htotal⟩ := ih (fun j hj => ha j (Nat.lt_succ_of_lt hj))
      (by linarith)
    let S := allocatedBalls c r n
    have hS : MeasurableSet S := measurableSet_allocatedBalls c r n
    have hcompl := measureReal_add_measureReal_compl (μ := μ) hS
    obtain ⟨s, hs, hmass⟩ := exists_ball_diff_mass μ hsphere (c n)
      (S := S) han (by change μ.real S = _ at htotal; linarith)
    let r' := Function.update r n s
    refine ⟨r', ?_, ?_⟩
    · intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · simpa only [r', Function.update_of_ne (ne_of_lt hj'),
          allocatedBalls_update_lt c r hj'.le] using hr j hj'
      · simpa only [r', Function.update_self, allocatedBalls_update_lt c r le_rfl]
          using And.intro hs hmass
    · rw [Finset.sum_range_succ, allocatedBalls_succ, show r' n = s by simp [r'],
        show allocatedBalls c r' n = S from allocatedBalls_update_lt c r le_rfl s]
      rw [show S ∪ ball (c n) s = S ∪ (ball (c n) s \ S) by
        ext x; simp]
      rw [measureReal_union (disjoint_sdiff_right) (measurableSet_ball.diff hS), hmass]
      exact congrArg (· + a n) htotal

end Mazya60.Direct
#print axioms Mazya60.Direct.exists_ball_diff_mass
#print axioms Mazya60.Direct.density_sphere_null
#print axioms Mazya60.Direct.exists_allocatedBalls
#print axioms Mazya60.Direct.allocatedCells_pairwise
#print axioms Mazya60.Direct.iUnion_allocatedCells
