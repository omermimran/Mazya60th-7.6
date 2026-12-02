import MazyaFourier

/-! Joint absolute integrability for the heat representation.
The only remaining hypothesis in `spatial_fourier_of_heat_slice` is the
positive-time Fourier slice identity. -/
open MeasureTheory Set
open scoped FourierTransform
noncomputable section
namespace Mazya60.Fourier

/-- Real Gaussian integrability obtained from the complex Gaussian theorem. -/
theorem real_gaussian_integrable {n : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Bessel.E n => Real.exp (-b * ‖x‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (b : ℂ)) (by simpa using hb) (0 : ℂ) (0 : Bessel.E n)
  have h' : Integrable (fun x : Bessel.E n =>
      Complex.exp (-(b : ℂ) * (‖x‖ : ℂ)^2)) := by
    simpa only [zero_mul, add_zero] using h
  convert h'.norm using 1
  ext x
  rw [Complex.norm_exp]
  simp [Complex.mul_re, pow_two]

/-- Spatial Gaussian integral with the dimension explicitly evaluated. -/
theorem real_gaussian_integral {n : ℕ} {b : ℝ} (hb : 0 < b) :
    (∫ x : Bessel.E n, Real.exp (-b * ‖x‖ ^ 2)) =
      (Real.pi / b) ^ ((n : ℝ) / 2) := by
  simpa [Bessel.E, finrank_euclideanSpace] using
    (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Bessel.E n) hb)

/-- Keep the time exponential, unlike the off-diagonal size estimate. -/
theorem second_integrand_bound_decay (n : ℕ) {r q s : ℝ}
    (hs : 0 < s) (hq : q ^ 2 ≤ r ^ 2) :
    abs (Bessel.secondIntegrand n r q s) ≤
      (2 * (4 * Real.pi) ^ (-(n : ℝ) / 2) *
        s ^ (-(n : ℝ) / 2) * Real.exp (-s)) *
          Real.exp (-(r ^ 2 / 8 / s)) := by
  let z : ℝ := r ^ 2 / 8 / s
  let c : ℝ := (4 * Real.pi) ^ (-(n : ℝ) / 2)
  let p : ℝ := s ^ (-(n : ℝ) / 2)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq0 : 0 ≤ q ^ 2 / (4 * s) := by positivity
  have he : r ^ 2 / (4 * s) = 2 * z := by
    dsimp [z]
    field_simp [ne_of_gt hs] <;> ring
  have hqz : q ^ 2 / (4 * s) ≤ 2 * z := by
    rw [← he]
    exact div_le_div_of_nonneg_right hq (by positivity)
  have hpoly : abs (1 / 2 - q ^ 2 / (4 * s)) ≤ 1 / 2 + 2 * z := by
    apply abs_le.mpr
    constructor <;> linarith
  have hsmall : abs (1 / 2 - q ^ 2 / (4 * s)) * Real.exp (-2*z) ≤
      2 * Real.exp (-z) :=
    (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans
      (Bessel.gaussian_absorption hz)
  have hfactor : abs (Bessel.secondIntegrand n r q s) =
      c * p * Real.exp (-s) *
        (abs (1 / 2 - q ^ 2 / (4 * s)) * Real.exp (-2*z)) := by
    unfold Bessel.secondIntegrand
    change abs (c * p * (1 / 2 - q ^ 2 / (4 * s)) *
      Real.exp (-s - r ^ 2 / (4*s))) = _
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hp,
      abs_of_nonneg (Real.exp_pos _).le, he, sub_eq_add_neg (-s) (2*z), Real.exp_add]
    ring
  calc
    _ = _ := hfactor
    _ ≤ c * p * Real.exp (-s) * (2 * Real.exp (-z)) :=
      mul_le_mul_of_nonneg_left hsmall
        (mul_nonneg (mul_nonneg hc hp) (Real.exp_pos _).le)
    _ = _ := by dsimp [c, p, z]; ring

/-- The Gaussian coefficient in the spatial majorant. -/
def sliceCoeff (n : ℕ) (s : ℝ) : ℝ :=
  2 * (4 * Real.pi) ^ (-(n : ℝ) / 2) * s ^ (-(n : ℝ) / 2) * Real.exp (-s)

def sliceMajorant {n : ℕ} (s : ℝ) (x : Bessel.E n) : ℝ :=
  sliceCoeff n s * Real.exp (-(1 / (8*s)) * ‖x‖^2)

def sliceMassConstant (n : ℕ) : ℝ :=
  2 * (4 * Real.pi) ^ (-(n : ℝ) / 2) * (8 * Real.pi) ^ ((n : ℝ) / 2)

theorem slice_majorant_integrable {n : ℕ} {s : ℝ} (hs : 0 < s) :
    Integrable (sliceMajorant (n := n) s) := by
  exact (real_gaussian_integrable (n := n)
    (b := 1 / (8*s)) (by positivity)).const_mul (sliceCoeff n s)

/-- Gaussian volume cancels the entire negative power of time. -/
theorem slice_majorant_integral {n : ℕ} {s : ℝ} (hs : 0 < s) :
    (∫ x : Bessel.E n, sliceMajorant s x) = sliceMassConstant n * Real.exp (-s) := by
  unfold sliceMajorant
  rw [integral_const_mul, real_gaussian_integral (by positivity : 0 < 1 / (8*s))]
  have he : Real.pi / (1 / (8*s)) = (8 * Real.pi) * s := by
    field_simp [ne_of_gt hs] <;> ring
  rw [he, Real.mul_rpow (by positivity : 0 ≤ 8 * Real.pi) hs.le]
  have hp : s ^ (-(n : ℝ) / 2) * s ^ ((n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hs]
    rw [show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  unfold sliceCoeff sliceMassConstant
  calc
    _ = 2 * (4 * Real.pi) ^ (-(n : ℝ) / 2) *
        (8 * Real.pi) ^ ((n : ℝ) / 2) * Real.exp (-s) *
        (s ^ (-(n : ℝ) / 2) * s ^ ((n : ℝ) / 2)) := by ring
    _ = _ := by rw [hp, mul_one]

theorem phase_norm {n : ℕ} (x ξ : Bessel.E n) : ‖phase x ξ‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem oscillatory_slice_bound {n : ℕ} (i : Fin n) (ξ x : Bessel.E n)
    {s : ℝ} (hs : 0 < s) :
    ‖phase x ξ * heatSlice i s x‖ ≤ sliceMajorant s x := by
  rw [norm_mul, phase_norm, one_mul]
  unfold heatSlice sliceMajorant sliceCoeff
  rw [Complex.norm_real, Real.norm_eq_abs]
  have he : -(‖x‖ ^ 2 / 8 / s) = -(1 / (8*s)) * ‖x‖ ^ 2 := by
    field_simp [ne_of_gt hs] <;> ring
  have h := second_integrand_bound_decay n hs (Bessel.coordinate_sq_le i x)
  rw [he] at h
  exact h

theorem oscillatory_heat_measurable {n : ℕ} (i : Fin n) (ξ : Bessel.E n) :
    Measurable (Function.uncurry
      (fun (x : Bessel.E n) (s : ℝ) => phase x ξ * heatSlice i s x)) := by
  unfold Function.uncurry phase heatSlice Bessel.secondIntegrand
  fun_prop

theorem oscillatory_slice_integrable {n : ℕ} (i : Fin n) (ξ : Bessel.E n)
    {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : Bessel.E n => phase x ξ * heatSlice i s x) := by
  have hm : Measurable (fun x : Bessel.E n => phase x ξ * heatSlice i s x) := by
    unfold phase heatSlice Bessel.secondIntegrand
    fun_prop
  refine (slice_majorant_integrable (n := n) hs).mono' hm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun x => oscillatory_slice_bound i ξ x hs)

/-- The joint-integrability hypothesis of the previous Fourier module. -/
theorem oscillatory_heat_integrable {n : ℕ} (i : Fin n) (ξ : Bessel.E n) :
    Integrable (Function.uncurry
      (fun (x : Bessel.E n) (s : ℝ) => phase x ξ * heatSlice i s x))
      ((volume : Measure (Bessel.E n)).prod
        ((volume : Measure ℝ).restrict (Ioi 0))) := by
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)
  let F : Bessel.E n × ℝ → ℂ := Function.uncurry
    (fun (x : Bessel.E n) (s : ℝ) => phase x ξ * heatSlice i s x)
  have hFm : Measurable F := oscillatory_heat_measurable i ξ
  change Integrable F ((volume : Measure (Bessel.E n)).prod ν)
  apply (integrable_prod_iff' hFm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    exact oscillatory_slice_integrable i ξ hs
  · have h_exp : Integrable (fun s : ℝ => Real.exp (-s)) ν := by
      change IntegrableOn (fun s : ℝ => Real.exp (-s)) (Ioi 0) volume
      simpa only [neg_one_mul] using
        (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0)
    have hm : Measurable (fun s : ℝ => ∫ x : Bessel.E n, ‖F (x,s)‖) := by
      have hsmeas : StronglyMeasurable (Function.uncurry
          (fun (s : ℝ) (x : Bessel.E n) => ‖F (x,s)‖)) := by
        exact (hFm.norm.comp measurable_swap).stronglyMeasurable
      exact hsmeas.integral_prod_right.measurable
    refine (h_exp.const_mul (sliceMassConstant n)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    have hi := oscillatory_slice_integrable i ξ hs
    have hnonneg : 0 ≤ ∫ x : Bessel.E n, ‖F (x,s)‖ :=
      integral_nonneg (fun _ => norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc
      _ ≤ ∫ x : Bessel.E n, sliceMajorant s x :=
        integral_mono hi.norm (slice_majorant_integrable hs)
          (fun x => oscillatory_slice_bound i ξ x hs)
      _ = _ := slice_majorant_integral hs

/-- The Fourier identity now only needs the individual slice identity. -/
theorem spatial_fourier_of_heat_slice {n : ℕ} (i : Fin n) (ξ : Bessel.E n)
    (hslice : ∀ s > 0, FourierTransform.fourier (heatSlice i s) ξ =
      (↑(coordinateFrequency i ξ *
        (s * Real.exp (-((1 + radialFrequency ξ)*s)))) : ℂ)) :
    FourierTransform.fourier (fun x => (Bessel.spatialKernel i x : ℂ)) ξ =
      (symbol i ξ : ℂ) :=
  spatial_fourier_of_slices i ξ (oscillatory_heat_integrable i ξ) hslice

/-- The spatial kernel itself is integrable: use the zero-frequency slice. -/
theorem spatial_kernel_integrable_complex {n : ℕ} (i : Fin n) :
    Integrable (fun x : Bessel.E n => (Bessel.spatialKernel i x : ℂ)) := by
  have h := (oscillatory_heat_integrable i (0 : Bessel.E n)).integral_prod_left
  apply h.congr
  filter_upwards [] with x
  change (∫ s : ℝ in Ioi 0, phase x (0 : Bessel.E n) * heatSlice i s x) = _
  have hp : phase x (0 : Bessel.E n) = 1 := by simp [phase]
  simp only [hp, one_mul]
  exact heat_integral i x

end Mazya60.Fourier

#print axioms Mazya60.Fourier.real_gaussian_integrable
#print axioms Mazya60.Fourier.second_integrand_bound_decay
#print axioms Mazya60.Fourier.slice_majorant_integral
#print axioms Mazya60.Fourier.oscillatory_heat_integrable
#print axioms Mazya60.Fourier.spatial_kernel_integrable_complex
#print axioms Mazya60.Fourier.spatial_fourier_of_heat_slice
