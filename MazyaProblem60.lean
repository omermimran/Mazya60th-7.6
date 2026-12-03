import MazyaDirectFourierCapacity
import MazyaDirectLocalization
import MazyaDirectSobolevNorm

/-! The direct proof of the four equivalent formulations of Maz'ya's Problem 60. -/
open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Mazya60.DirectTarget

/-- The directional multiplier estimate is equivalent to the restricted
Fourier-energy test, the weak trace estimate, and the directional
capacity bound. -/
theorem problem60 : Problem60Goal := by
  intro n hn i a ha
  obtain ⟨C, hC0, hC, hs⟩ := quantitative n hn
  have hSC : HasFiniteBound (strongBound i a) → HasFiniteBound (capacityBound i a) := by
    rintro ⟨A, hA0, hAt, hA⟩
    exact ⟨A, hA0, hAt, necessity i a hA0 hAt hA⟩
  have hCS : HasFiniteBound (capacityBound i a) → HasFiniteBound (strongBound i a) := by
    rintro ⟨A, hA0, hAt, hA⟩
    exact ⟨C*A, mul_ne_zero hC0 hA0, ENNReal.mul_ne_top hC hAt, hs i a A ha hAt hA⟩
  have hSF : HasFiniteBound (strongBound i a) → HasFiniteBound (fourierBound i a) := by
    rintro ⟨A, hA0, hAt, hA⟩
    exact ⟨A, hA0, hAt, fourier_of_strong i a ha hA0 hAt hA⟩
  have hFC : HasFiniteBound (fourierBound i a) → HasFiniteBound (capacityBound i a) := by
    rintro ⟨J, hJ0, hJt, hJ⟩
    exact ⟨J, hJ0, hJt, capacity_of_fourier i a ha hJt hJ⟩
  have hSW : HasFiniteBound (strongBound i a) → HasFiniteBound (weakBound i a) := by
    rintro ⟨A, hA0, hAt, hA⟩
    exact ⟨A, hA0, hAt, weak_of_strong i a hA⟩
  have hWC : HasFiniteBound (weakBound i a) → HasFiniteBound (capacityBound i a) := by
    rintro ⟨W, hW0, hWt, hW⟩
    exact ⟨W, hW0, hWt, capacity_of_weak i a hW0 hWt hW⟩
  exact ⟨⟨hSF, hCS ∘ hFC⟩, ⟨hSW, hCS ∘ hWC⟩, ⟨hSC, hCS⟩⟩

/-- The squared inequality in Problem 60 with the ordinary Sobolev norm. -/
def sobolevStrongBound {n : ℕ} (i : Fin n) (a : E n → ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ u : Test n,
    (∫⁻ x, ENNReal.ofReal ((a x * D i u.1 x)^2)) ≤ C * sobolevEnergy u

theorem finite_sobolevStrong_iff {n : ℕ} (i : Fin n) (a : E n → ℝ) :
    HasFiniteBound (sobolevStrongBound i a) ↔ HasFiniteBound (strongBound i a) := by
  constructor
  · rintro ⟨C, hC0, hC, h⟩
    exact ⟨C, hC0, hC, fun u =>
      (h u).trans (mul_le_mul_of_nonneg_left (sobolevEnergy_comparison u).1 bot_le)⟩
  · rintro ⟨C, hC0, hC, h⟩
    refine ⟨C*2, mul_ne_zero hC0 (by norm_num), ENNReal.mul_ne_top hC (by norm_num), fun u => ?_⟩
    exact (h u).trans ((mul_le_mul_of_nonneg_left (sobolevEnergy_comparison u).2 bot_le).trans_eq
      (mul_assoc _ _ _).symm)

theorem problem60_sobolev (n : ℕ) (hn : 3 < n) (i : Fin n) (a : E n → ℝ)
    (ha : Measurable a) :
    (HasFiniteBound (sobolevStrongBound i a) ↔ HasFiniteBound (fourierBound i a)) ∧
    (HasFiniteBound (sobolevStrongBound i a) ↔ HasFiniteBound (weakBound i a)) ∧
    (HasFiniteBound (sobolevStrongBound i a) ↔ HasFiniteBound (capacityBound i a)) := by
  obtain ⟨h₁, h₂, h₃⟩ := problem60 n hn i a ha
  exact ⟨(finite_sobolevStrong_iff i a).trans h₁,
    (finite_sobolevStrong_iff i a).trans h₂, (finite_sobolevStrong_iff i a).trans h₃⟩

/-- The explicit Fourier criterion for the last coordinate in Maz'ya's question. -/
theorem problem60_last_coordinate (n : ℕ) (hn : 3 < n) (a : E n → ℝ) (ha : Measurable a) :
    HasFiniteBound (sobolevStrongBound ⟨n-1, by omega⟩ a) ↔
      HasFiniteBound (fourierBound ⟨n-1, by omega⟩ a) :=
  (problem60_sobolev n hn ⟨n-1, by omega⟩ a ha).1

end Mazya60.DirectTarget
#print axioms Mazya60.DirectTarget.problem60

#print axioms Mazya60.DirectTarget.problem60_last_coordinate
