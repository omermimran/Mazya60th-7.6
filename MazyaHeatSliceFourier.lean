import MazyaHeatIntegrability

/-!
# Positive-time heat slice Fourier identity

Use directional integration by parts twice, rather than a construction of
Schwartz-space Gaussian elements. All integrability and derivative hypotheses
are discharged below. The file is a draft for compilation against Mathlib.
-/
open MeasureTheory Set
open scoped FourierTransform
noncomputable section
namespace Mazya60.Fourier

abbrev coordDir {n : ℕ} (i : Fin n) : Bessel.E n := EuclideanSpace.single i 1

theorem coord_dir_apply {n : ℕ} (i : Fin n) : coordDir i i = 1 := by
  simp [coordDir]

theorem inner_coord_left {n : ℕ} (i : Fin n) (x : Bessel.E n) :
    @inner ℝ (Bessel.E n) _ (coordDir i) x = x i := by
  simp [coordDir, EuclideanSpace.inner_single_left]

theorem inner_coord_right {n : ℕ} (i : Fin n) (x : Bessel.E n) :
    @inner ℝ (Bessel.E n) _ x (coordDir i) = x i := by
  simp [coordDir, EuclideanSpace.inner_single_right]

theorem coord_line {n : ℕ} (i : Fin n) (x : Bessel.E n) (t : ℝ) :
    (x + t • coordDir i) i = x i + t := by
  change x i + t * coordDir i i = _
  rw [coord_dir_apply, mul_one]

theorem norm_sq_coord_line {n : ℕ} (i : Fin n) (x : Bessel.E n) (t : ℝ) :
    ‖x + t • coordDir i‖^2 = ‖x‖^2 + 2*t*x i + t^2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq x]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_coord_left, inner_coord_right, coord_dir_apply]
  ring

/-- Unnormalized Gaussian, and its first two coordinate derivatives. -/
def gauss {n : ℕ} (b : ℝ) (x : Bessel.E n) : ℂ :=
  Complex.exp ((-b * ‖x‖^2 : ℝ) : ℂ)

def gaussD {n : ℕ} (b : ℝ) (i : Fin n) (x : Bessel.E n) : ℂ :=
  ((-2*b*x i : ℝ) : ℂ) * gauss b x

def gaussDD {n : ℕ} (b : ℝ) (i : Fin n) (x : Bessel.E n) : ℂ :=
  ((4*b^2*(x i)^2 - 2*b : ℝ) : ℂ) * gauss b x

theorem gauss_line_derivative {n : ℕ} (b : ℝ) (i : Fin n) (x : Bessel.E n) :
    HasLineDerivAt ℝ (gauss b) (gaussD b i x) x (coordDir i) := by
  have ht := hasDerivAt_id (0 : ℝ)
  have hp : HasDerivAt (fun t : ℝ => ‖x‖^2 + 2*t*x i + t^2)
      (2*x i) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (‖x‖^2)).add
      ((ht.const_mul 2).mul_const (x i))).add (ht.pow 2) using 1 <;>
      norm_num <;> (try funext t) <;> simp <;> ring
  have he := (hp.const_mul (-b)).ofReal_comp.cexp
  unfold HasLineDerivAt
  have hf : (fun t : ℝ => gauss b (x + t • coordDir i)) =
      (fun t : ℝ => Complex.exp ((-b * (‖x‖^2 + 2*t*x i + t^2) : ℝ) : ℂ)) := by
    funext t
    rw [gauss, norm_sq_coord_line]
  rw [hf]
  convert he using 1 <;> simp [gaussD, gauss] <;> ring

theorem gaussD_line_derivative {n : ℕ} (b : ℝ) (i : Fin n) (x : Bessel.E n) :
    HasLineDerivAt ℝ (gaussD b i) (gaussDD b i x) x (coordDir i) := by
  have h := gauss_line_derivative b i x
  unfold HasLineDerivAt at h ⊢
  have hc : HasDerivAt (fun t : ℝ => (-2*b*(x i + t) : ℝ)) (-2*b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x i)).const_mul (-2*b)
  have hp := hc.ofReal_comp.mul h
  have hf : (fun t : ℝ => gaussD b i (x + t • coordDir i)) =
      (fun t : ℝ => ((-2*b*(x i+t) : ℝ) : ℂ) * gauss b (x+t • coordDir i)) := by
    funext t
    rw [gaussD, coord_line]
  rw [hf]
  convert hp using 1 <;> simp [gaussDD, gaussD] <;> ring

def phaseRate {n : ℕ} (i : Fin n) (ξ : Bessel.E n) : ℂ :=
  ((-2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I

theorem phase_line_derivative {n : ℕ} (i : Fin n) (ξ x : Bessel.E n) :
    HasLineDerivAt ℝ (fun y => phase y ξ) (phaseRate i ξ * phase x ξ)
      x (coordDir i) := by
  let a : ℝ := @inner ℝ (Bessel.E n) _ x ξ
  have h : HasDerivAt (fun t : ℝ => -2*Real.pi*(a+t*ξ i))
      (-2*Real.pi*ξ i) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (ξ i)).const_add a).const_mul
      (-2*Real.pi)
  have h' := (h.ofReal_comp.mul_const Complex.I).cexp
  unfold HasLineDerivAt
  have hf : (fun t : ℝ => phase (x+t • coordDir i) ξ) =
      (fun t : ℝ => Complex.exp ((↑(-2*Real.pi*(a+t*ξ i)) : ℂ)*Complex.I)) := by
    funext t
    simp only [phase, inner_add_left, real_inner_smul_left, inner_coord_left, a]
  rw [hf]
  convert h' using 1 <;> simp [phaseRate, phase, a] <;> ring

/-- Polynomial factors of degree at most two are absorbed by half the Gaussian. -/
theorem gaussian_poly_integrable {n : ℕ} {b A : ℝ} (hb : 0 < b) (hA : 0 ≤ A)
    (p : Bessel.E n → ℝ) (hp : Measurable p)
    (hbound : ∀ x, |p x| ≤ A * (1 + ‖x‖^2)) :
    Integrable (fun x => (p x : ℂ) * gauss b x) := by
  have hm : Measurable (fun x => (p x : ℂ) * gauss b x) := by
    unfold gauss
    fun_prop
  have hi := (real_gaussian_integrable (n := n) (b := b/2) (by positivity)).const_mul
    (A * (1 + (b/2)⁻¹))
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [] with x
  have hz : 0 ≤ b/2 * ‖x‖^2 := by positivity
  have h1 : 1 ≤ Real.exp (b/2 * ‖x‖^2) := Real.one_le_exp hz
  have h2 : ‖x‖^2 ≤ (b/2)⁻¹ * Real.exp (b/2 * ‖x‖^2) :=
    Real.le_inv_mul_exp _ (by positivity)
  have hs : 1+‖x‖^2 ≤ (1+(b/2)⁻¹)*Real.exp (b/2*‖x‖^2) := by
    linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, gauss, Complex.norm_exp_ofReal]
  calc
    _ ≤ (A * (1 + ‖x‖^2)) * Real.exp (-b * ‖x‖^2) :=
      mul_le_mul_of_nonneg_right (hbound x) (Real.exp_nonneg _)
    _ ≤ (A * ((1+(b/2)⁻¹)*Real.exp (b/2*‖x‖^2))) * Real.exp (-b*‖x‖^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hA) (Real.exp_nonneg _)
    _ = _ := by
      change _ = (A*(1+(b/2)⁻¹))*Real.exp (-(b/2)*‖x‖^2)
      rw [show -(b/2)*‖x‖^2 = b/2*‖x‖^2 + (-b*‖x‖^2) by ring, Real.exp_add]
      ring

theorem gauss_integrable {n : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (gauss (n := n) b) := by
  have h := gaussian_poly_integrable hb (by norm_num : (0 : ℝ) ≤ 1)
    (fun _ : Bessel.E n => (1 : ℝ)) measurable_const (by intro x; simp)
  simpa using h

theorem gaussD_integrable {n : ℕ} {b : ℝ} (hb : 0 < b) (i : Fin n) :
    Integrable (gaussD b i) := by
  unfold gaussD
  apply gaussian_poly_integrable hb (A := 2*b) (by positivity) _ (by fun_prop)
  intro x
  have hq : |x i| ≤ 1+‖x‖^2 := by
    have h := Bessel.coordinate_abs_le i x
    nlinarith [sq_nonneg (‖x‖-1)]
  rw [abs_mul, abs_of_nonpos (by linarith : -2*b ≤ 0)]
  convert mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*b) using 1 <;> ring

theorem gaussDD_integrable {n : ℕ} {b : ℝ} (hb : 0 < b) (i : Fin n) :
    Integrable (gaussDD b i) := by
  unfold gaussDD
  apply gaussian_poly_integrable hb (A := 4*b^2+2*b) (by positivity) _ (by fun_prop)
  intro x
  have hq := Bessel.coordinate_sq_le i x
  have hq' := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 4*b^2)
  have h1 : 0 ≤ 4*b^2*(x i)^2 := by positivity
  have h2 : 0 ≤ 2*b*‖x‖^2 := by positivity
  have h3 : 0 ≤ 4*b^2 := by positivity
  apply abs_le.mpr
  constructor <;> nlinarith only [hq', h1, h2, h3, hb]

/-- Multiplying an integrable function by the Fourier character preserves integrability. -/
theorem phase_mul_integrable {n : ℕ} (ξ : Bessel.E n) {f : Bessel.E n → ℂ}
    (hf : Integrable f) : Integrable (fun x => phase x ξ * f x) := by
  have hp : Measurable (fun x => phase x ξ) := by unfold phase; fun_prop
  refine hf.norm.mono' (hp.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [] with x
  rw [norm_mul, phase_norm, one_mul]

/-- Directional Fourier integration by parts, with all hypotheses explicit. -/
theorem fourier_of_line_derivative {n : ℕ} (i : Fin n) (ξ : Bessel.E n)
    {f g : Bessel.E n → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hd : ∀ x, HasLineDerivAt ℝ f (g x) x (coordDir i)) :
    FourierTransform.fourier g ξ = -phaseRate i ξ * FourierTransform.fourier f ξ := by
  have hfg : Integrable (fun x => (phaseRate i ξ * phase x ξ) * f x) := by
    simpa only [mul_assoc] using (phase_mul_integrable ξ hf).const_mul (phaseRate i ξ)
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) (v := coordDir i)
    (f := fun x => phase x ξ) (f' := fun x => phaseRate i ξ * phase x ξ)
    (g := f) (g' := g) (μ := volume)
    hfg (phase_mul_integrable ξ hg) (phase_mul_integrable ξ hf)
    (fun x _ => phase_line_derivative i ξ x) (fun x _ => hd x)
  change (∫ x, phase x ξ * g x) = -(∫ x, (phaseRate i ξ * phase x ξ) * f x) at h
  rw [fourier_phase, fourier_phase, h]
  simp only [mul_assoc, integral_const_mul, neg_mul]

theorem gaussDD_fourier {n : ℕ} {b : ℝ} (hb : 0 < b) (i : Fin n) (ξ : Bessel.E n) :
    FourierTransform.fourier (gaussDD b i) ξ =
      -(coordinateFrequency i ξ : ℂ) * FourierTransform.fourier (gauss b) ξ := by
  rw [fourier_of_line_derivative i ξ (gaussD_integrable hb i) (gaussDD_integrable hb i)
    (gaussD_line_derivative b i),
    fourier_of_line_derivative i ξ (gauss_integrable hb) (gaussD_integrable hb i)
    (gauss_line_derivative b i)]
  unfold phaseRate coordinateFrequency
  push_cast
  calc
    _ = (2 * (Real.pi : ℂ) * (ξ i : ℂ))^2 * Complex.I^2 *
          FourierTransform.fourier (gauss b) ξ := by ring
    _ = _ := by rw [Complex.I_sq]; ring

/-- Convert Mathlib's Gaussian formula from complex powers to real powers. -/
theorem gauss_fourier_real {n : ℕ} {b : ℝ} (hb : 0 < b) (ξ : Bessel.E n) :
    FourierTransform.fourier (gauss b) ξ =
      (((Real.pi/b)^((n:ℝ)/2) * Real.exp (-Real.pi^2*‖ξ‖^2/b) : ℝ) : ℂ) := by
  have hf : gauss (n := n) b =
      (fun x => Complex.exp (-(b : ℂ) * (‖x‖ : ℂ)^2)) := by
    funext x
    unfold gauss
    push_cast <;> rfl
  rw [hf, gaussian_transform (by simpa using hb)]
  have hd : Module.finrank ℝ (Bessel.E n) = n := by simp [Bessel.E, finrank_euclideanSpace]
  rw [hd]
  have hp := Complex.ofReal_cpow (x := Real.pi/b) (by positivity) ((n:ℝ)/2)
  have he : ((Real.pi/b : ℝ) : ℂ) = (Real.pi : ℂ)/(b:ℂ) := by push_cast <;> rfl
  have hn : ((((n:ℝ)/2 : ℝ)) : ℂ) = (n:ℂ)/2 := by push_cast <;> rfl
  rw [he, hn] at hp
  rw [← hp]
  have hexp : (-(Real.pi : ℂ)^2 * (‖ξ‖ : ℂ)^2 / (b:ℂ)) =
      ((-Real.pi^2*‖ξ‖^2/b : ℝ) : ℂ) := by push_cast <;> ring
  rw [hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul]

/-- Fourier transform commutes with scalar multiplication in phase form. -/
theorem fourier_const_mul {n : ℕ} (c : ℂ) (f : Bessel.E n → ℂ) (ξ : Bessel.E n) :
    FourierTransform.fourier (fun x => c * f x) ξ = c * FourierTransform.fourier f ξ := by
  rw [fourier_phase, fourier_phase, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

def heatNorm (n : ℕ) (s : ℝ) : ℝ :=
  (4*Real.pi)^(-(n:ℝ)/2) * s^(-(n:ℝ)/2)

/-- The explicit heat slice is minus the second Gaussian derivative times s e^(-s). -/
theorem heat_slice_eq_gaussDD {n : ℕ} (i : Fin n) {s : ℝ} (hs : 0 < s) :
    heatSlice i s = fun x => ((-s*Real.exp (-s)*heatNorm n s : ℝ) : ℂ) *
      gaussDD (1/(4*s)) i x := by
  funext x
  unfold heatSlice Bessel.secondIntegrand gaussDD gauss heatNorm
  have he : -s - ‖x‖^2/(4*s) = -s + (-(1/(4*s))*‖x‖^2) := by ring
  rw [he, Real.exp_add, ← Complex.ofReal_exp]
  push_cast
  field_simp [ne_of_gt hs] <;> ring

theorem heat_normalization {n : ℕ} {s : ℝ} (hs : 0 < s) :
    heatNorm n s * (Real.pi/(1/(4*s)))^((n:ℝ)/2) = 1 := by
  unfold heatNorm
  have he : Real.pi/(1/(4*s)) = (4*Real.pi)*s := by
    field_simp [ne_of_gt hs] <;> ring
  rw [he, ← Real.mul_rpow (by positivity : 0 ≤ 4*Real.pi) hs.le,
    ← Real.rpow_add (by positivity : 0 < (4*Real.pi)*s)]
  rw [show -(n:ℝ)/2+(n:ℝ)/2 = 0 by ring, Real.rpow_zero]

/-- The positive-time identity, with no analytic hypotheses left. -/
theorem heat_slice_fourier {n : ℕ} (i : Fin n) (ξ : Bessel.E n) (s : ℝ) (hs : 0 < s) :
    FourierTransform.fourier (heatSlice i s) ξ =
      (↑(coordinateFrequency i ξ * (s * Real.exp (-((1+radialFrequency ξ)*s)))) : ℂ) := by
  rw [heat_slice_eq_gaussDD i hs, fourier_const_mul,
    gaussDD_fourier (by positivity : 0 < 1/(4*s)), gauss_fourier_real (by positivity : 0 < 1/(4*s))]
  -- Work in the real subfield, then cancel the heat normalization.
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul]
  congr 1
  have he : -((1+radialFrequency ξ)*s) = -s + (-Real.pi^2*‖ξ‖^2/(1/(4*s))) := by
    unfold radialFrequency
    field_simp [ne_of_gt hs] <;> ring
  rw [he, Real.exp_add]
  calc
    _ = coordinateFrequency i ξ * (s * (Real.exp (-s) *
        Real.exp (-Real.pi^2*‖ξ‖^2/(1/(4*s))))) *
        (heatNorm n s * (Real.pi/(1/(4*s)))^((n:ℝ)/2)) := by ring
    _ = _ := by rw [heat_normalization hs, mul_one]

/-- Concrete Fourier multiplier identity for the integrated Bessel kernel. -/
theorem spatial_fourier {n : ℕ} (i : Fin n) (ξ : Bessel.E n) :
    FourierTransform.fourier (fun x => (Bessel.spatialKernel i x : ℂ)) ξ =
      (symbol i ξ : ℂ) :=
  spatial_fourier_of_heat_slice i ξ (heat_slice_fourier i ξ)

end Mazya60.Fourier

#print axioms Mazya60.Fourier.gauss_line_derivative
#print axioms Mazya60.Fourier.gaussD_line_derivative
#print axioms Mazya60.Fourier.gaussian_poly_integrable
#print axioms Mazya60.Fourier.fourier_of_line_derivative
#print axioms Mazya60.Fourier.gaussDD_fourier
#print axioms Mazya60.Fourier.heat_slice_fourier
#print axioms Mazya60.Fourier.spatial_fourier
