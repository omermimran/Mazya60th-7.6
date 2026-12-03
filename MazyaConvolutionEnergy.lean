import MazyaHeatSliceFourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Concrete Bessel convolution energy on Schwartz functions

The convolution is only assumed integrable, not Schwartz. The mixed
Fourier pairing follows from Mathlib's general Fourier Fubini identity.
Extension to weighted L² and identification with the Sobolev dual norm
are separate subsequent steps.
-/

open MeasureTheory Real
open scoped FourierTransform ComplexInnerProductSpace ContDiff
noncomputable section
namespace Mazya60.Fourier

/-- Complexification of the concrete real Bessel kernel. -/
def complexKernel {n : ℕ} (i : Fin n) : Bessel.E n → ℂ :=
  fun x => (Bessel.spatialKernel i x : ℂ)

/-- Convolution with the concrete kernel, using Lebesgue measure. -/
def kernelConvolution {n : ℕ} (i : Fin n) (f : Bessel.E n → ℂ) : Bessel.E n → ℂ :=
  MeasureTheory.convolution (complexKernel i) f (ContinuousLinearMap.mul ℂ ℂ) volume

theorem kernel_convolution_integrable {n : ℕ} (i : Fin n)
    {f : Bessel.E n → ℂ} (hf : Integrable f) :
    Integrable (kernelConvolution i f) := by
  unfold kernelConvolution complexKernel
  exact Integrable.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
    (spatial_kernel_integrable_complex i) hf

/-- The actual convolution has the desired multiplier, for every L¹ input. -/
theorem kernel_convolution_fourier {n : ℕ} (i : Fin n)
    {f : Bessel.E n → ℂ} (hf : Integrable f) (ξ : Bessel.E n) :
    FourierTransform.fourier (kernelConvolution i f) ξ =
      (symbol i ξ : ℂ) * FourierTransform.fourier f ξ := by
  unfold kernelConvolution complexKernel
  rw [Real.fourier_mul_convolution_eq (spatial_kernel_integrable_complex i) hf,
    spatial_fourier]

/-- A mixed Parseval identity: one argument is merely L¹, the other Schwartz. -/
theorem mixed_parseval {n : ℕ} {f : Bessel.E n → ℂ}
    (hf : Integrable f) (g : SchwartzMap (Bessel.E n) ℂ) :
    (∫ ξ : Bessel.E n, @inner ℂ ℂ _ (FourierTransform.fourier f ξ)
      (FourierTransform.fourier g ξ)) =
      ∫ x : Bessel.E n, @inner ℂ ℂ _ (f x) (g x) := by
  have h := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
    (innerSL ℂ) (μ := (volume : Measure (Bessel.E n)))
    (ν := (volume : Measure (Bessel.E n))) (L := innerₗ (Bessel.E n)) continuous_fourierChar
    continuous_inner hf (FourierTransform.fourier g).integrable
  simp only [flip_innerₗ] at h
  change (∫ ξ : Bessel.E n, @inner ℂ ℂ _ (FourierTransform.fourier f ξ)
      (FourierTransform.fourier g ξ)) =
    ∫ x : Bessel.E n, @inner ℂ ℂ _ (f x)
      (FourierTransformInv.fourierInv
        (FourierTransform.fourier g : Bessel.E n → ℂ) x) at h
  rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq] at h
  exact h

set_option maxHeartbeats 600000 in
/-- On an integrable L² input the classical Fourier integral agrees
almost everywhere with the Plancherel transform. -/
theorem fourier_integral_ae_eq_plancherel {n : ℕ} {f : Bessel.E n → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) :
    FourierTransform.fourier f =ᵐ[volume]
      ((FourierTransform.fourier (hf₂.toLp f) : Lp ℂ 2 (volume : Measure (Bessel.E n))) :
        Bessel.E n → ℂ) := by
  let V := Bessel.E n
  let v := hf₂.toLp f
  let vhat : Lp ℂ 2 (volume : Measure V) := FourierTransform.fourier v
  have hfc : Continuous (FourierTransform.fourier f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  apply ae_eq_of_integral_contDiff_smul_eq hfc.locallyIntegrable
    ((Lp.memLp vhat).locallyIntegrable (by norm_num))
  intro g hg hgc
  let ψ : SchwartzMap V ℂ :=
    (hgc.comp_left Complex.ofRealCLM.map_zero).toSchwartzMap
      (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) from Complex.ofRealCLM.contDiff.comp hg)
  have hψ (x : V) : ψ x = (g x : ℂ) := rfl
  have hp := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (μ := (volume : Measure V))
    (ν := (volume : Measure V)) (L := innerₗ V) continuous_fourierChar
    continuous_inner hf ψ.integrable
  simp only [flip_innerₗ] at hp
  change (∫ x : V, FourierTransform.fourier f x * ψ x) =
    ∫ x : V, f x * FourierTransform.fourier (ψ : V → ℂ) x at hp
  have hd := congrArg (fun T : TemperedDistribution V ℂ => T ψ)
    (Lp.fourier_toTemperedDistribution_eq v)
  change (FourierTransform.fourier (v : TemperedDistribution V ℂ)) ψ =
    (vhat : TemperedDistribution V ℂ) ψ at hd
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at hd
  have hreplace : (∫ x : V, f x * FourierTransform.fourier (ψ : V → ℂ) x) =
      ∫ x : V, FourierTransform.fourier ψ x • v x := by
    apply integral_congr_ae
    filter_upwards [hf₂.coeFn_toLp] with x hx
    change v x = f x at hx
    rw [hx, SchwartzMap.fourier_coe]
    exact mul_comm _ _
  calc
    (∫ x : V, g x • FourierTransform.fourier f x) =
        ∫ x : V, FourierTransform.fourier f x * ψ x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change g x • FourierTransform.fourier f x = FourierTransform.fourier f x * ψ x
        rw [hψ, Complex.real_smul, mul_comm]
    _ = _ := hp.trans (hreplace.trans (hd.trans (by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change ψ x • vhat x = g x • vhat x
        rw [hψ, smul_eq_mul, Complex.real_smul])))


/-- Scalar algebra for the nonnegative multiplier. -/
theorem inner_real_mul_self (m : ℝ) (z : ℂ) :
    @inner ℂ ℂ _ ((m : ℂ) * z) z = ((m * ‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← smul_eq_mul, inner_smul_left, inner_self_eq_norm_sq_to_K]
  simp <;> push_cast <;> ring

/-- Spectral energy of a Schwartz input. -/
def spectralEnergy {n : ℕ} (i : Fin n) (f : SchwartzMap (Bessel.E n) ℂ) : ℝ :=
  ∫ ξ : Bessel.E n, symbol i ξ * ‖FourierTransform.fourier f ξ‖ ^ 2

/-- Exact quadratic energy identity for the actual convolution. -/
theorem convolution_energy_identity {n : ℕ} (i : Fin n)
    (f : SchwartzMap (Bessel.E n) ℂ) :
    (∫ x : Bessel.E n, @inner ℂ ℂ _ (kernelConvolution i f x) (f x)) =
      (spectralEnergy i f : ℂ) := by
  rw [← mixed_parseval (kernel_convolution_integrable i f.integrable) f]
  unfold spectralEnergy
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [kernel_convolution_fourier i f.integrable]
  rw [← SchwartzMap.fourier_coe]
  exact inner_real_mul_self _ _

/-- Parseval with the classical Fourier integrals of L¹ ∩ L² inputs. -/
theorem mixed_parseval_l1_l2 {n : ℕ} {f g : Bessel.E n → ℂ}
    (hf : Integrable f) (hg : Integrable g) (hf₂ : MemLp f 2) (hg₂ : MemLp g 2) :
    (∫ ξ : Bessel.E n, @inner ℂ ℂ _ (FourierTransform.fourier f ξ)
      (FourierTransform.fourier g ξ)) =
      ∫ x : Bessel.E n, @inner ℂ ℂ _ (f x) (g x) := by
  let F : Lp ℂ 2 (volume : Measure (Bessel.E n)) := FourierTransform.fourier (hf₂.toLp f)
  let G : Lp ℂ 2 (volume : Measure (Bessel.E n)) := FourierTransform.fourier (hg₂.toLp g)
  calc
    _ = ∫ ξ : Bessel.E n, @inner ℂ ℂ _ (F ξ) (G ξ) := by
      apply integral_congr_ae
      filter_upwards [fourier_integral_ae_eq_plancherel hf hf₂,
        fourier_integral_ae_eq_plancherel hg hg₂] with x hx hy
      rw [hx, hy]
    _ = ∫ x : Bessel.E n, @inner ℂ ℂ _ (hf₂.toLp f x) (hg₂.toLp g x) := by
      exact Lp.inner_fourier_eq (hf₂.toLp f) (hg₂.toLp g)
    _ = _ := integral_congr_ae (by
      filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with x hx hy
      rw [hx, hy])

/-- Bounded integrable inputs produce square-integrable convolutions. -/
theorem kernel_convolution_memLp_two_of_bounded {n : ℕ} (i : Fin n)
    {f : Bessel.E n → ℂ} (hf : Integrable f) {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) :
    MemLp (kernelConvolution i f) 2 := by
  have hk := spatial_kernel_integrable_complex i
  have hi := kernel_convolution_integrable i hf
  have hbound (x : Bessel.E n) :
      ‖kernelConvolution i f x‖ ≤ M * ∫ y : Bessel.E n, ‖complexKernel i y‖ := by
    rw [← integral_const_mul]
    unfold kernelConvolution MeasureTheory.convolution
    apply norm_integral_le_of_norm_le (hk.norm.const_mul M)
    exact Filter.Eventually.of_forall fun y => by
      change ‖complexKernel i y * f (x-y)‖ ≤ M * ‖complexKernel i y‖
      rw [norm_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
  apply (hi.norm.const_mul (M * ∫ y : Bessel.E n, ‖complexKernel i y‖)).mono'
    (hi.aestronglyMeasurable.norm.pow 2)
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg (kernelConvolution i f x))

/-- The concrete convolution has the spectral energy on L¹ ∩ L² when
its output is square-integrable. -/
theorem convolution_energy_l1_l2 {n : ℕ} (i : Fin n) {f : Bessel.E n → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) (hk₂ : MemLp (kernelConvolution i f) 2) :
    (∫ x : Bessel.E n, @inner ℂ ℂ _ (kernelConvolution i f x) (f x)) =
      (↑(∫ ξ : Bessel.E n, symbol i ξ * ‖FourierTransform.fourier f ξ‖^2) : ℂ) := by
  rw [← mixed_parseval_l1_l2 (kernel_convolution_integrable i hf) hf hk₂ hf₂,
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [kernel_convolution_fourier i hf]
  exact inner_real_mul_self _ _

/-- The Bessel convolution has nonnegative real energy on bounded L¹ ∩ L² inputs. -/
theorem convolution_energy_nonneg_of_bounded {n : ℕ} (i : Fin n)
    {f : Bessel.E n → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2)
    {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) :
    0 ≤ (∫ x : Bessel.E n, @inner ℂ ℂ _ (kernelConvolution i f x) (f x)).re := by
  rw [convolution_energy_l1_l2 i hf hf₂ (kernel_convolution_memLp_two_of_bounded i hf hb),
    Complex.ofReal_re]
  exact integral_nonneg fun ξ => mul_nonneg (symbol_nonneg i ξ) (sq_nonneg _)

/-- Integrability of the energy density (the symbol is bounded by 1/4). -/
theorem spectral_energy_integrable {n : ℕ} (i : Fin n)
    (f : SchwartzMap (Bessel.E n) ℂ) :
    Integrable (fun ξ : Bessel.E n => symbol i ξ * ‖FourierTransform.fourier f ξ‖ ^ 2) := by
  let g := FourierTransform.fourier f
  have hsq : Integrable (fun ξ : Bessel.E n => ‖g ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (g.memLp 2).aestronglyMeasurable).mp (g.memLp 2)
  have hm : Continuous (symbol i) := by
    unfold symbol coordinateFrequency radialFrequency
    have hc : Continuous (fun ξ : Bessel.E n => ξ i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    refine (continuous_const.mul (hc.pow 2)).div
      ((continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).pow 2) ?_
    intro ξ
    exact ne_of_gt (by positivity)
  refine (hsq.const_mul (1/4 : ℝ)).mono' (hm.mul (g.continuous.norm.pow 2)).aestronglyMeasurable ?_
  filter_upwards [] with ξ
  change ‖symbol i ξ * ‖g ξ‖ ^ 2‖ ≤ (1/4 : ℝ) * ‖g ξ‖ ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (symbol_nonneg i ξ) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (symbol_le_quarter i ξ) (sq_nonneg _)

/-- Nonnegativity of the spectral energy. -/
theorem spectral_energy_nonneg {n : ℕ} (i : Fin n)
    (f : SchwartzMap (Bessel.E n) ℂ) : 0 ≤ spectralEnergy i f := by
  unfold spectralEnergy
  exact integral_nonneg (fun ξ => mul_nonneg (symbol_nonneg i ξ) (sq_nonneg _))

/-- The unweighted quadratic bound follows from Plancherel. -/
theorem spectral_energy_le {n : ℕ} (i : Fin n)
    (f : SchwartzMap (Bessel.E n) ℂ) :
    spectralEnergy i f ≤ (1/4 : ℝ) * (∫ x : Bessel.E n, ‖f x‖ ^ 2) := by
  let g := FourierTransform.fourier f
  have hsq : Integrable (fun ξ : Bessel.E n => ‖g ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (g.memLp 2).aestronglyMeasurable).mp (g.memLp 2)
  unfold spectralEnergy
  rw [← SchwartzMap.integral_norm_sq_fourier f, ← integral_const_mul]
  exact integral_mono (spectral_energy_integrable i f) (hsq.const_mul (1/4 : ℝ))
    (fun ξ => mul_le_mul_of_nonneg_right (symbol_le_quarter i ξ) (sq_nonneg _))

/-- The actual kernel is positive semidefinite on Schwartz functions. -/
theorem convolution_energy_nonneg {n : ℕ} (i : Fin n)
    (f : SchwartzMap (Bessel.E n) ℂ) :
    0 ≤ (∫ x : Bessel.E n, @inner ℂ ℂ _ (kernelConvolution i f x) (f x)).re := by
  rw [convolution_energy_identity]
  simpa using spectral_energy_nonneg i f

end Mazya60.Fourier

#print axioms Mazya60.Fourier.kernel_convolution_fourier
#print axioms Mazya60.Fourier.mixed_parseval
#print axioms Mazya60.Fourier.convolution_energy_identity
#print axioms Mazya60.Fourier.spectral_energy_integrable
#print axioms Mazya60.Fourier.spectral_energy_le
#print axioms Mazya60.Fourier.convolution_energy_nonneg
#print axioms Mazya60.Fourier.fourier_integral_ae_eq_plancherel
#print axioms Mazya60.Fourier.convolution_energy_l1_l2
#print axioms Mazya60.Fourier.convolution_energy_nonneg_of_bounded
