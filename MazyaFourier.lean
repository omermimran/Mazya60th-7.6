import MazyaSpatialKernel

/-!
# Fourier realization: exact time integration and Fubini assembly

Mathlib uses the character exp(-2*pi*i*<x,ξ>).
The slice transform and joint integrability in `spatial_fourier_of_slices`
are explicit remaining analytic obligations, not axioms or proved facts.
-/
open MeasureTheory Set
open scoped FourierTransform
noncomputable section
namespace Mazya60.Fourier

/-- The Laplace transform of s, with the Gamma(2) normalization. -/
theorem laplace_first_moment {b : ℝ} (hb : 0 < b) :
    (∫ s : ℝ in Ioi 0, s * Real.exp (-(b*s))) = (1/b)^2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (2 : ℝ)) (r := b) (by norm_num) hb
  have hG : Real.Gamma 2 = 1 := by
    have hg := Real.Gamma_add_one (s := (1 : ℝ)) (by norm_num)
    simpa [Real.Gamma_one] using hg
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num,
    Real.rpow_one, Real.rpow_ofNat, hG, mul_one] using h

theorem laplace_first_moment_integrable {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun s : ℝ => s * Real.exp (-(b*s))) (Ioi 0) volume := by
  have h := Bessel.scaled_gamma_integrable (a := (2 : ℝ)) (b := b)
    (by norm_num) hb
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using h

/-- Squared frequency and squared coordinate frequency in Mathlib's convention. -/
def radialFrequency {n : ℕ} (ξ : Bessel.E n) : ℝ :=
  (2 * Real.pi)^2 * ‖ξ‖^2

def coordinateFrequency {n : ℕ} (i : Fin n) (ξ : Bessel.E n) : ℝ :=
  (2 * Real.pi)^2 * (ξ i)^2

def symbol {n : ℕ} (i : Fin n) (ξ : Bessel.E n) : ℝ :=
  coordinateFrequency i ξ / (1 + radialFrequency ξ)^2

theorem symbol_nonneg {n : ℕ} (i : Fin n) (ξ : Bessel.E n) :
    0 ≤ symbol i ξ := by
  unfold symbol coordinateFrequency radialFrequency
  positivity

theorem symbol_le_quarter {n : ℕ} (i : Fin n) (ξ : Bessel.E n) :
    symbol i ξ ≤ 1/4 := by
  have hR : 0 ≤ radialFrequency ξ := by unfold radialFrequency; positivity
  have hq : coordinateFrequency i ξ ≤ radialFrequency ξ := by
    unfold coordinateFrequency radialFrequency
    exact mul_le_mul_of_nonneg_left (Bessel.coordinate_sq_le i ξ) (sq_nonneg _)
  unfold symbol
  apply (div_le_iff₀ (by positivity : 0 < (1 + radialFrequency ξ)^2)).2
  nlinarith only [hq, sq_nonneg (radialFrequency ξ - 1)]

/-- Exact time-frequency integral, including the factor from two derivatives. -/
theorem time_frequency_integral {n : ℕ} (i : Fin n) (ξ : Bessel.E n) :
    (∫ s : ℝ in Ioi 0, coordinateFrequency i ξ *
      (s * Real.exp (-((1 + radialFrequency ξ)*s)))) = symbol i ξ := by
  have hb : 0 < 1 + radialFrequency ξ := by unfold radialFrequency; positivity
  rw [integral_const_mul, laplace_first_moment hb]
  unfold symbol
  field_simp [ne_of_gt hb] <;> ring

/-- A complex version of the same exact time integration. -/
theorem time_frequency_integral_complex {n : ℕ} (i : Fin n) (ξ : Bessel.E n) :
    (∫ s : ℝ in Ioi 0, (↑(coordinateFrequency i ξ *
      (s * Real.exp (-((1 + radialFrequency ξ)*s)))) : ℂ)) = ↑(symbol i ξ) := by
  rw [integral_complex_ofReal, time_frequency_integral]

/-- Heat slice of the real kernel, with its complex embedding. -/
def heatSlice {n : ℕ} (i : Fin n) (s : ℝ) (x : Bessel.E n) : ℂ :=
  (Bessel.secondIntegrand n ‖x‖ (x i) s : ℂ)

def phase {n : ℕ} (x ξ : Bessel.E n) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * @inner ℝ (Bessel.E n) _ x ξ) : ℂ) * Complex.I)

/-- The phase form of Mathlib's Fourier transform. -/
theorem fourier_phase {n : ℕ} (f : Bessel.E n → ℂ) (ξ : Bessel.E n) :
    FourierTransform.fourier f ξ = ∫ x, phase x ξ * f x := by
  rw [Real.fourier_eq']
  simp only [phase, smul_eq_mul]

/-- The Gaussian transform from Mathlib, specialized to our spatial domain.
    We retain the complex-power normalization here rather than hiding a
    conversion to real powers inside a simplification tactic. -/
theorem gaussian_transform {n : ℕ} {b : ℂ} (hb : 0 < b.re)
    (ξ : Bessel.E n) :
    FourierTransform.fourier
      (fun x : Bessel.E n => Complex.exp (-b * (‖x‖ : ℂ)^2)) ξ =
      ((Real.pi : ℂ) / b) ^ ((Module.finrank ℝ (Bessel.E n) : ℂ) / 2) *
        Complex.exp (-(Real.pi : ℂ)^2 * (‖ξ‖ : ℂ)^2 / b) := by
  exact fourier_gaussian_innerProductSpace hb ξ

/-- The actual scalar heat integral agrees with its complex embedding. -/
theorem heat_integral {n : ℕ} (i : Fin n) (x : Bessel.E n) :
    (∫ s : ℝ in Ioi 0, heatSlice i s x) = (Bessel.spatialKernel i x : ℂ) := by
  unfold heatSlice Bessel.spatialKernel Bessel.scalarKernel
  exact integral_complex_ofReal

/-- Fubini assembly for the concrete kernel.
The hypotheses are joint absolute integrability of the oscillatory heat
integrand and the transform of each positive-time heat slice. -/
theorem spatial_fourier_of_slices {n : ℕ} (i : Fin n) (ξ : Bessel.E n)
    (hjoint : Integrable (Function.uncurry
      (fun (x : Bessel.E n) (s : ℝ) => phase x ξ * heatSlice i s x))
      ((volume : Measure (Bessel.E n)).prod
        ((volume : Measure ℝ).restrict (Ioi 0))))
    (hslice : ∀ s > 0, FourierTransform.fourier (heatSlice i s) ξ =
      (↑(coordinateFrequency i ξ *
        (s * Real.exp (-((1 + radialFrequency ξ)*s)))) : ℂ)) :
    FourierTransform.fourier (fun x => (Bessel.spatialKernel i x : ℂ)) ξ =
      (symbol i ξ : ℂ) := by
  rw [fourier_phase]
  calc
    _ = ∫ x : Bessel.E n, ∫ s : ℝ in Ioi 0, phase x ξ * heatSlice i s x := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [integral_const_mul, heat_integral]
    _ = ∫ s : ℝ in Ioi 0, ∫ x : Bessel.E n, phase x ξ * heatSlice i s x :=
      integral_integral_swap hjoint
    _ = ∫ s : ℝ in Ioi 0, (↑(coordinateFrequency i ξ *
        (s * Real.exp (-((1 + radialFrequency ξ)*s)))) : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      dsimp only
      rw [← fourier_phase]
      exact hslice s hs
    _ = _ := time_frequency_integral_complex i ξ

end Mazya60.Fourier

#print axioms Mazya60.Fourier.laplace_first_moment
#print axioms Mazya60.Fourier.laplace_first_moment_integrable
#print axioms Mazya60.Fourier.symbol_le_quarter
#print axioms Mazya60.Fourier.time_frequency_integral
#print axioms Mazya60.Fourier.spatial_fourier_of_slices
#print axioms Mazya60.Fourier.gaussian_transform
