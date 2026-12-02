import Mathlib

/-! Abstract capacity/weak testing equivalence. The measure here is μ=|a|² dx.
The analytic inputs (rescaling of smooth functions, and inner regularity
on derivative superlevel sets) are explicit parameters. This file is
standalone, with no imports of other Mazya files. -/

open Set MeasureTheory
open scoped ENNReal

noncomputable section
namespace Mazya60.WeakCapacity

variable {X U : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Capacity of K for the constraint Du ≥ 1 on K. -/
def capacity (D : U → X → ℝ) (energy : U → ℝ≥0∞)
    (K : Set X) : ℝ≥0∞ :=
  ⨅ u : {v : U // ∀ x ∈ K, 1 ≤ D v x}, energy u.1

/-- Domination of compact-set mass by directional capacity. -/
def CompactBound (μ : Measure X) (D : U → X → ℝ)
    (energy : U → ℝ≥0∞) (A : ℝ≥0∞) : Prop :=
  ∀ K : Set X, IsCompact K → μ K ≤ A * capacity D energy K

/-- One-sided weak L² estimate, in its non-strict level-set version. -/
def WeakBound (μ : Measure X) (D : U → X → ℝ)
    (energy : U → ℝ≥0∞) (A : ℝ≥0∞) : Prop :=
  ∀ (u : U) (t : ℝ), 0 < t →
    μ {x | t ≤ D u x} ≤ A * (energy u / ENNReal.ofReal (t ^ 2))

/-- Weak testing follows from compact domination. The regularity
    assumption is precisely compact inner regularity for superlevel sets. -/
theorem weak_of_compact (μ : Measure X) (D : U → X → ℝ)
    (energy : U → ℝ≥0∞) {A : ℝ≥0∞}
    (hc : CompactBound μ D energy A)
    (scale : U → ℝ → U)
    (hD : ∀ u t x, 0 < t → D (scale u t) x = D u x / t)
    (henergy : ∀ u t, 0 < t →
      energy (scale u t) = energy u / ENNReal.ofReal (t ^ 2))
    (hregular : ∀ u : U, ∀ t : ℝ,
      μ {x | t ≤ D u x} ≤
        ⨆ K : {s : Set X // IsCompact s ∧ s ⊆ {x | t ≤ D u x}}, μ K.1) :
    WeakBound μ D energy A := by
  intro u t ht
  apply (hregular u t).trans
  apply iSup_le
  intro K
  have hadm : ∀ x ∈ K.1, 1 ≤ D (scale u t) x := by
    intro x hx
    rw [hD u t x ht]
    apply (le_div_iff₀ ht).2
    simpa using K.2.2 hx
  have hcap : capacity D energy K.1 ≤ energy (scale u t) := by
    unfold capacity
    let v : {w : U // ∀ x ∈ K.1, 1 ≤ D w x} :=
      Subtype.mk (scale u t) hadm
    exact iInf_le (fun w : {w : U // ∀ x ∈ K.1, 1 ≤ D w x} => energy w.val) v
  calc
    μ K.1 ≤ A * capacity D energy K.1 := hc K.1 K.2.1
    _ ≤ A * energy (scale u t) := by gcongr
    _ = A * (energy u / ENNReal.ofReal (t ^ 2)) := by rw [henergy u t ht]

/-- Conversely the level t=1 suffices for compact domination. -/
theorem compact_of_weak (μ : Measure X) (D : U → X → ℝ)
    (energy : U → ℝ≥0∞) {A : ℝ≥0∞}
    (hA0 : A ≠ 0) (hAtop : A ≠ ⊤)
    (hw : WeakBound μ D energy A) : CompactBound μ D energy A := by
  intro K _
  have hh : μ K / A ≤ capacity D energy K := by
    unfold capacity
    apply le_iInf
    intro u
    apply (ENNReal.div_le_iff hA0 hAtop).2
    calc
      μ K ≤ μ {x | 1 ≤ D u.1 x} := measure_mono (fun x hx => u.2 x hx)
      _ ≤ A * energy u.1 := by
        simpa using hw u.1 1 (by norm_num)
      _ = energy u.1 * A := mul_comm _ _
  have hh' := (ENNReal.div_le_iff hA0 hAtop).1 hh
  simpa only [mul_comm] using hh'

/-- The exact comparison for every positive finite constant A. -/
theorem compact_iff_weak (μ : Measure X) (D : U → X → ℝ)
    (energy : U → ℝ≥0∞) {A : ℝ≥0∞}
    (hA0 : A ≠ 0) (hAtop : A ≠ ⊤)
    (scale : U → ℝ → U)
    (hD : ∀ u t x, 0 < t → D (scale u t) x = D u x / t)
    (henergy : ∀ u t, 0 < t →
      energy (scale u t) = energy u / ENNReal.ofReal (t ^ 2))
    (hregular : ∀ u : U, ∀ t : ℝ,
      μ {x | t ≤ D u x} ≤
        ⨆ K : {s : Set X // IsCompact s ∧ s ⊆ {x | t ≤ D u x}}, μ K.1) :
    CompactBound μ D energy A ↔ WeakBound μ D energy A := by
  constructor
  · intro hc
    exact weak_of_compact μ D energy hc scale hD henergy hregular
  · intro hw
    exact compact_of_weak μ D energy hA0 hAtop hw

end Mazya60.WeakCapacity

namespace Mazya60.Duality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The final Hilbert duality step in J ≤ 4ρ. Its hypothesis is the
    L¹ estimate from layer cake, extended to the Hilbert completion.
    The layer-cake estimate itself is not proved here. -/
theorem indicator_energy_of_dual_bound (v : H) {A m : ℝ}
    (hA : 0 ≤ A) (hm : 0 ≤ m)
    (hdual : ∀ u : H, abs (inner ℝ u v) ≤
      2 * Real.sqrt (A * m) * ‖u‖) :
    ‖v‖ ^ 2 ≤ 4 * A * m := by
  have h := hdual v
  have heq : inner ℝ v v = ‖v‖ ^ 2 :=
    real_inner_self_eq_norm_sq v
  rw [heq, abs_of_nonneg (sq_nonneg _)] at h
  have hn : 0 ≤ ‖v‖ := norm_nonneg _
  by_cases hz : ‖v‖ = 0
  · simpa [hz] using (show 0 ≤ 4 * A * m by positivity)
  · have hp : 0 < ‖v‖ := lt_of_le_of_ne hn (Ne.symm hz)
    have hb : ‖v‖ ≤ 2 * Real.sqrt (A * m) := by
      apply (mul_le_mul_iff_left₀ hp).mp
      simpa only [pow_two] using h
    have hs := mul_le_mul hb hb hn (by positivity : 0 ≤ 2 * Real.sqrt (A * m))
    have hsqrt := Real.sq_sqrt (mul_nonneg hA hm)
    nlinarith

end Mazya60.Duality

#print axioms Mazya60.WeakCapacity.compact_iff_weak
#print axioms Mazya60.Duality.indicator_energy_of_dual_bound
