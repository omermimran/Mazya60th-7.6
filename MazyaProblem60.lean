import MazyaDirectFourierCapacity
import MazyaDirectLocalization
import MazyaDirectSobolevNorm

/-! The direct proof of the four equivalent formulations of Maz'ya's Problem 60. -/
open Set MeasureTheory
open scoped ENNReal MeasureTheory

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

/-- The four bounds for the Sobolev formulation depend only on the
coefficient's Lebesgue almost-everywhere equivalence class. -/
theorem problem60_bounds_congr_ae {n : ℕ} (i : Fin n) {a b : E n → ℝ}
    (hab : a =ᵐ[volume] b) (C : ℝ≥0∞) :
    sobolevStrongBound i a C = sobolevStrongBound i b C ∧
    fourierBound i a C = fourierBound i b C ∧
    weakBound i a C = weakBound i b C ∧
    capacityBound i a C = capacityBound i b C := by
  have hm (K : Set (E n)) : mass a K = mass b K :=
    lintegral_congr_ae ((ae_restrict_of_ae hab).mono fun x hx => by dsimp only; rw [hx])
  have ht (K : Set (E n)) (ξ : E n) :
      restrictedTransform a K ξ = restrictedTransform b K ξ :=
    integral_congr_ae ((ae_restrict_of_ae hab).mono fun x hx => by dsimp only; rw [hx])
  have he (K : Set (E n)) : restrictedEnergy i a K = restrictedEnergy i b K :=
    lintegral_congr fun ξ => by rw [ht K ξ]
  have hs (u : Test n) :
      (∫⁻ x, ENNReal.ofReal ((a x * D i u.1 x)^2)) =
      ∫⁻ x, ENNReal.ofReal ((b x * D i u.1 x)^2) :=
    lintegral_congr_ae (hab.mono fun x hx => by dsimp only; rw [hx])
  exact ⟨by simp only [sobolevStrongBound, hs],
    by simp only [fourierBound, locallySquareIntegrable, hm, he],
    by simp only [weakBound, hm], by simp only [capacityBound, hm]⟩

/-- The Sobolev characterization for real Lebesgue-measurable coefficients.
`AEMeasurable a volume` expresses measurability for completed Lebesgue measure. -/
theorem problem60_sobolev_lebesgue (n : ℕ) (hn : 3 < n) (i : Fin n)
    (a : E n → ℝ) (ha : AEMeasurable a volume) :
    (HasFiniteBound (sobolevStrongBound i a) ↔ HasFiniteBound (fourierBound i a)) ∧
    (HasFiniteBound (sobolevStrongBound i a) ↔ HasFiniteBound (weakBound i a)) ∧
    (HasFiniteBound (sobolevStrongBound i a) ↔ HasFiniteBound (capacityBound i a)) := by
  let b := ha.mk a
  have hc := problem60_bounds_congr_ae i ha.ae_eq_mk
  have hs : sobolevStrongBound i a = sobolevStrongBound i b := funext fun C => (hc C).1
  have hf : fourierBound i a = fourierBound i b := funext fun C => (hc C).2.1
  have hw : weakBound i a = weakBound i b := funext fun C => (hc C).2.2.1
  have hp : capacityBound i a = capacityBound i b := funext fun C => (hc C).2.2.2
  rw [hs, hf, hw, hp]
  exact problem60_sobolev n hn i b ha.measurable_mk

/-- Problem 60 in the last coordinate for real Lebesgue-measurable coefficients. -/
theorem problem60_last_coordinate_lebesgue (n : ℕ) (hn : 3 < n)
    (a : E n → ℝ) (ha : AEMeasurable a volume) :
    HasFiniteBound (sobolevStrongBound ⟨n-1, by omega⟩ a) ↔
      HasFiniteBound (fourierBound ⟨n-1, by omega⟩ a) :=
  (problem60_sobolev_lebesgue n hn ⟨n-1, by omega⟩ a ha).1

end Mazya60.DirectTarget
#print axioms Mazya60.DirectTarget.problem60

#print axioms Mazya60.DirectTarget.problem60_last_coordinate

#print axioms Mazya60.DirectTarget.problem60_last_coordinate_lebesgue
