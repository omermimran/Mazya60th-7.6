import MazyaDirectSobolevFourier

/-! Exact comparison with the usual ordered-coordinate W²,² norm on tests. -/
open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap BigOperators

noncomputable section
namespace Mazya60.DirectTarget

private def squareIntegral {n : ℕ} (u : Test n) : ℝ := ∫ x, (u.1 x)^2

/-- Squared W²,² norm with all ordered second partial derivatives. -/
def sobolevEnergy {n : ℕ} (u : Test n) : ℝ≥0∞ :=
  ENNReal.ofReal (squareIntegral u + (∑ j : Fin n, squareIntegral (derivativeTest u j)) +
    ∑ j : Fin n, ∑ k : Fin n, squareIntegral (derivativeTest (derivativeTest u j) k))

private def testSpectrum {n : ℕ} (u : Test n) (ξ : E n) : ℝ :=
  ‖𝓕 (complexTest u) ξ‖^2

private theorem testSpectrum_integrable {n : ℕ} (u : Test n) : Integrable (testSpectrum u) := by
  have h := (𝓕 (complexTest u)).memLp 2 (volume : Measure (E n))
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

private theorem squareIntegral_eq_spectrum {n : ℕ} (u : Test n) :
    squareIntegral u = ∫ ξ, testSpectrum u ξ := by
  unfold squareIntegral testSpectrum
  rw [SchwartzMap.integral_norm_sq_fourier]
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private def coordSq {n : ℕ} (j : Fin n) (ξ : E n) : ℝ :=
  (2 * Real.pi)^2 * (ξ j)^2

private theorem testSpectrum_derivative {n : ℕ} (u : Test n) (j : Fin n) (ξ : E n) :
    testSpectrum (derivativeTest u j) ξ = coordSq j ξ * testSpectrum u ξ := by
  have h : 𝓕 (complexTest (derivativeTest u j)) ξ =
      (2 * Real.pi * Complex.I) * ((ξ j : ℝ) : ℂ) * 𝓕 (complexTest u) ξ :=
    fourier_complex_D u j ξ
  unfold testSpectrum coordSq
  rw [h]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, mul_pow, sq_abs]

private theorem sum_coordSq {n : ℕ} (ξ : E n) :
    (∑ j : Fin n, coordSq j ξ) = (2 * Real.pi)^2 * ‖ξ‖^2 := by
  simp only [coordSq, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]

private theorem fourier_L_norm_sq_expanded {n : ℕ} (u : Test n) (ξ : E n) :
    ‖𝓕 (complexL u) ξ‖^2 =
      testSpectrum u ξ + 2 * (∑ j : Fin n, testSpectrum (derivativeTest u j) ξ) +
        ∑ j : Fin n, ∑ k : Fin n, testSpectrum (derivativeTest (derivativeTest u j) k) ξ := by
  have hsum : (∑ j : Fin n, testSpectrum (derivativeTest u j) ξ) =
      ((2 * Real.pi)^2 * ‖ξ‖^2) * testSpectrum u ξ := by
    simp only [testSpectrum_derivative, ← Finset.sum_mul, sum_coordSq]
  have hsum2 : (∑ j : Fin n, ∑ k : Fin n, testSpectrum (derivativeTest (derivativeTest u j) k) ξ) =
      ((2 * Real.pi)^2 * ‖ξ‖^2)^2 * testSpectrum u ξ := by
    calc
      _ = ∑ j : Fin n, ((2 * Real.pi)^2 * ‖ξ‖^2) *
          testSpectrum (derivativeTest u j) ξ := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [testSpectrum_derivative (derivativeTest u j), ← Finset.sum_mul, sum_coordSq]
      _ = _ := by rw [← Finset.mul_sum, hsum]; ring
  have hm : (1 + 4 * (Real.pi : ℂ)^2 * (‖ξ‖ : ℂ)^2) =
      ((1 + 4 * Real.pi^2 * ‖ξ‖^2 : ℝ) : ℂ) := by push_cast; rfl
  rw [fourier_complex_L, hm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    hsum, hsum2]
  unfold testSpectrum
  ring

/-- On smooth compactly supported tests the Bessel energy weights the
first derivatives twice and all other derivatives once. -/
theorem energy_eq_ordered_derivative_integrals {n : ℕ} (u : Test n) :
    energy u = ENNReal.ofReal (squareIntegral u +
      2 * (∑ j : Fin n, squareIntegral (derivativeTest u j)) +
      ∑ j : Fin n, ∑ k : Fin n, squareIntegral (derivativeTest (derivativeTest u j) k)) := by
  rw [energy_eq_fourier_complex_L]
  congr 1
  have h₁ : Integrable (fun ξ => ∑ j : Fin n, testSpectrum (derivativeTest u j) ξ) :=
    integrable_finsetSum _ fun j _ => testSpectrum_integrable _
  have h₂ (j : Fin n) : Integrable (fun ξ => ∑ k : Fin n,
    testSpectrum (derivativeTest (derivativeTest u j) k) ξ) :=
    integrable_finsetSum _ fun k _ => testSpectrum_integrable _
  have h₃ : Integrable (fun ξ => ∑ j : Fin n, ∑ k : Fin n,
    testSpectrum (derivativeTest (derivativeTest u j) k) ξ) :=
    integrable_finsetSum _ fun j _ => h₂ j
  calc
    _ = ∫ ξ, (testSpectrum u ξ + 2 * (∑ j : Fin n, testSpectrum (derivativeTest u j) ξ)) +
        ∑ j : Fin n, ∑ k : Fin n, testSpectrum (derivativeTest (derivativeTest u j) k) ξ :=
      integral_congr_ae (Filter.Eventually.of_forall (fourier_L_norm_sq_expanded u))
    _ = (∫ ξ, testSpectrum u ξ + 2 * (∑ j : Fin n, testSpectrum (derivativeTest u j) ξ)) +
        ∫ ξ, ∑ j : Fin n, ∑ k : Fin n, testSpectrum (derivativeTest (derivativeTest u j) k) ξ :=
      integral_add ((testSpectrum_integrable _).add (h₁.const_mul 2)) h₃
    _ = _ := by
      have hi : (∫ ξ, testSpectrum u ξ + 2 * (∑ j : Fin n, testSpectrum (derivativeTest u j) ξ)) =
          (∫ ξ, testSpectrum u ξ) + ∫ ξ, 2 * (∑ j : Fin n, testSpectrum (derivativeTest u j) ξ) :=
        integral_add (testSpectrum_integrable _) (h₁.const_mul _)
      rw [hi, integral_const_mul, integral_finsetSum _ (fun j _ => testSpectrum_integrable _),
        integral_finsetSum _ (fun j _ => h₂ j)]
      simp_rw [integral_finsetSum _ (fun k _ => testSpectrum_integrable _), ← squareIntegral_eq_spectrum]

/-- The original Sobolev norm and the Bessel norm have equivalent squares. -/
theorem sobolevEnergy_comparison {n : ℕ} (u : Test n) :
    sobolevEnergy u ≤ energy u ∧ energy u ≤ 2 * sobolevEnergy u := by
  have hnonneg (v : Test n) : 0 ≤ squareIntegral v := integral_nonneg fun _ => sq_nonneg _
  have h₁ : 0 ≤ ∑ j : Fin n, squareIntegral (derivativeTest u j) :=
    Finset.sum_nonneg fun _ _ => hnonneg _
  have h₂ : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, squareIntegral (derivativeTest (derivativeTest u j) k) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnonneg _
  rw [energy_eq_ordered_derivative_integrals]
  unfold sobolevEnergy
  constructor
  · exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
    exact ENNReal.ofReal_le_ofReal (by linarith [hnonneg u])

end Mazya60.DirectTarget
#print axioms Mazya60.DirectTarget.sobolevEnergy_comparison
