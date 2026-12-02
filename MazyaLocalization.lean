import Mathlib

/-!
# Mazya 60: local-to-global assembly

The weighted derivative is represented by a nonnegative integrand W.
All integrals and sums are in ENNReal. The cutoff identity and the
summed Sobolev energy estimate are hypotheses, not yet proved for H².
We need only a countable measurable cover, not disjointness.
-/

open Set MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Mazya60.Localization

variable {X U : Type*} [MeasurableSpace X]

/-- Summing local estimates after applying cutoff maps to the test
    function. No finiteness of the measure or of the integrals is needed. -/
theorem global_of_local (μ : Measure X)
    (W : U → X → ℝ≥0∞) (energy : U → ℝ≥0∞)
    (Q : ℕ → Set X) (hQ : ∀ j, MeasurableSet (Q j))
    (hcover : (⋃ j, Q j) = Set.univ)
    (cut : ℕ → U → U) (A B : ℝ≥0∞)
    (hcut : ∀ j u x, x ∈ Q j → W u x = W (cut j u) x)
    (hlocal : ∀ j u, (∫⁻ x in Q j, W u x ∂μ) ≤ A * energy u)
    (henergy : ∀ u, (∑' j, energy (cut j u)) ≤ B * energy u) :
    ∀ u, (∫⁻ x, W u x ∂μ) ≤ (A * B) * energy u := by
  intro u
  have hsum : (∫⁻ x, W u x ∂μ) ≤ ∑' j, ∫⁻ x in Q j, W u x ∂μ := by
    have h := lintegral_iUnion_le (μ := μ) Q (W u)
    rw [hcover, Measure.restrict_univ] at h
    exact h
  have hcell : ∀ j, (∫⁻ x in Q j, W u x ∂μ) ≤ A * energy (cut j u) := by
    intro j
    calc
      (∫⁻ x in Q j, W u x ∂μ) = ∫⁻ x in Q j, W (cut j u) x ∂μ :=
        setLIntegral_congr_fun (hQ j) (fun x hx => hcut j u x hx)
      _ ≤ A * energy (cut j u) := hlocal j (cut j u)
  calc
    (∫⁻ x, W u x ∂μ) ≤ ∑' j, ∫⁻ x in Q j, W u x ∂μ := hsum
    _ ≤ ∑' j, A * energy (cut j u) := ENNReal.tsum_le_tsum hcell
    _ = A * ∑' j, energy (cut j u) := ENNReal.tsum_mul_left
    _ ≤ A * (B * energy u) := by
      gcongr <;> exact henergy u
    _ = (A * B) * energy u := (mul_assoc _ _ _).symm

/-- Passage from uniformly bounded approximants, assuming monotone
    convergence has been established for their weighted integrals.
    Written separately so the limit argument has a small interface. -/
theorem local_of_approximation (μ : Measure X)
    (W : U → X → ℝ≥0∞) (Wn : ℕ → U → X → ℝ≥0∞)
    (energy : U → ℝ≥0∞) (Q : ℕ → Set X) (A : ℝ≥0∞)
    (hlim : ∀ j u, (∫⁻ x in Q j, W u x ∂μ) ≤
      ⨆ N : ℕ, ∫⁻ x in Q j, Wn N u x ∂μ)
    (hlocal : ∀ N j u, (∫⁻ x in Q j, Wn N u x ∂μ) ≤ A * energy u) :
    ∀ j u, (∫⁻ x in Q j, W u x ∂μ) ≤ A * energy u := by
  intro j u
  apply (hlim j u).trans
  exact iSup_le (fun N => hlocal N j u)

/-- Use Mathlib's monotone convergence theorem to discharge the integral
    limit hypothesis. The remaining convergence input is pointwise. -/
theorem local_of_monotone (μ : Measure X)
    (W : U → X → ℝ≥0∞) (Wn : ℕ → U → X → ℝ≥0∞)
    (energy : U → ℝ≥0∞) (Q : ℕ → Set X) (A : ℝ≥0∞)
    (hmeas : ∀ N u, Measurable (Wn N u))
    (hmono : ∀ u, Monotone (fun N : ℕ => Wn N u))
    (hlim : ∀ u x, W u x = ⨆ N : ℕ, Wn N u x)
    (hlocal : ∀ N j u, (∫⁻ x in Q j, Wn N u x ∂μ) ≤ A * energy u) :
    ∀ j u, (∫⁻ x in Q j, W u x ∂μ) ≤ A * energy u := by
  apply local_of_approximation μ W Wn energy Q A _ hlocal
  intro j u
  calc
    (∫⁻ x in Q j, W u x ∂μ) = ∫⁻ x in Q j, (⨆ N : ℕ, Wn N u x) ∂μ :=
      lintegral_congr (hlim u)
    _ = ⨆ N : ℕ, ∫⁻ x in Q j, Wn N u x ∂μ :=
      lintegral_iSup (fun N => hmeas N u) (hmono u)
    _ ≤ _ := le_rfl

end Mazya60.Localization

#print axioms Mazya60.Localization.global_of_local
#print axioms Mazya60.Localization.local_of_approximation
#print axioms Mazya60.Localization.local_of_monotone
