import MazyaConvolutionEnergy
import MazyaDirectBesselKernel
import MazyaDirectTesting

/-! Identify the weighted Bessel integral with a Lebesgue convolution. -/
open Set MeasureTheory
open scoped NNReal ENNReal ComplexInnerProductSpace FourierTransform

noncomputable section
namespace Mazya60.Bessel

/-- The weighted action with a real input is the real-valued Bessel convolution. -/
theorem weighted_pairKernel_convolution {n : ℕ} (hn : 0 < n) (i : Fin n)
    (w : E n → ℝ≥0) (hw : Measurable w) (f : E n → ℝ) (x : E n) :
    Fourier.kernelConvolution i (fun y => (↑((w y : ℝ)*f y) : ℂ)) x =
      (↑(∫ y, pairKernel i x y * f y ∂(volume.withDensity fun y => ↑(w y))) : ℂ) := by
  have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [E] using hn)
  rw [integral_withDensity_eq_integral_smul hw, ← integral_complex_ofReal]
  unfold Fourier.kernelConvolution
  rw [MeasureTheory.convolution_eq_swap]
  apply integral_congr_ae
  have hne : ∀ᵐ y ∂(volume : Measure (E n)), y ≠ x := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with y hy
  change (↑(spatialKernel i (x-y)) : ℂ) * (↑((w y : ℝ)*f y) : ℂ) =
    (↑((w y : ℝ) * (pairKernel i x y * f y)) : ℂ)
  rw [pairKernel, if_neg (Ne.symm hy)]
  push_cast
  ring

/-- Identification of the quadratic form with the Fourier energy of the weighted input. -/
theorem weighted_pairKernel_energy {n : ℕ} (hn : 0 < n) (i : Fin n)
    (w : E n → ℝ≥0) (hw : Measurable w) (f : E n → ℝ)
    (h₁ : Integrable (fun x => (↑((w x : ℝ)*f x) : ℂ)))
    (h₂ : MemLp (fun x => (↑((w x : ℝ)*f x) : ℂ)) 2)
    {B : ℝ} (hb : ∀ x, |(w x : ℝ)*f x| ≤ B) :
    (∫ x, f x * (∫ y, pairKernel i x y * f y ∂(volume.withDensity fun y => ↑(w y)))
      ∂(volume.withDensity fun x => ↑(w x))) =
    ∫ ξ : E n, Fourier.symbol i ξ *
      ‖FourierTransform.fourier (fun x => (↑((w x : ℝ)*f x) : ℂ)) ξ‖^2 := by
  let σ (x : E n) : ℂ := (↑((w x : ℝ)*f x) : ℂ)
  have hconv := Fourier.kernel_convolution_memLp_two_of_bounded i h₁
    (M := B) (fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb x)
  apply Complex.ofReal_injective
  rw [← Fourier.convolution_energy_l1_l2 i h₁ h₂ hconv,
    integral_withDensity_eq_integral_smul hw, ← integral_complex_ofReal]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [weighted_pairKernel_convolution hn i w hw f x]
    change (↑((w x : ℝ) * (f x * (∫ y, pairKernel i x y * f y
      ∂(volume.withDensity fun y => ↑(w y))))) : ℂ) = @inner ℂ ℂ _
        (↑(∫ y, pairKernel i x y * f y ∂(volume.withDensity fun y => ↑(w y))) : ℂ)
        (σ x)
    simp [σ, RCLike.inner_apply, mul_assoc, mul_left_comm, mul_comm]

/-- The positivity hypothesis in Section 3 for bounded integrable densities. -/
theorem weighted_pairKernel_positive {n : ℕ} (hn : 0 < n) (i : Fin n)
    (w : E n → ℝ≥0) (hw : Measurable w)
    (hwi : Integrable (fun x => (w x : ℝ))) {W : ℝ} (hW : 0 ≤ W)
    (hwb : ∀ x, (w x : ℝ) ≤ W) (f : E n → ℝ) (hf : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |f x| ≤ M) :
    0 ≤ ∫ x, f x * (∫ y, pairKernel i x y * f y ∂(volume.withDensity fun y => ↑(w y)))
      ∂(volume.withDensity fun x => ↑(w x)) := by
  let σ (x : E n) : ℂ := (↑((w x : ℝ)*f x) : ℂ)
  have hσm : Measurable σ := Complex.continuous_ofReal.measurable.comp (hw.coe_nnreal_real.mul hf)
  have hσb (x : E n) : ‖σ x‖ ≤ W*M := by
    rw [show ‖σ x‖ = (w x : ℝ)*|f x| by simp [σ, Complex.norm_real, Real.norm_eq_abs, abs_mul]]
    exact mul_le_mul (hwb x) (hb x) (abs_nonneg _) hW
  have hσ₁ : Integrable σ :=
    (hwi.const_mul M).mono' hσm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [show ‖σ x‖ = (w x : ℝ)*|f x| by simp [σ, Complex.norm_real, Real.norm_eq_abs, abs_mul]]
      exact (mul_le_mul_of_nonneg_left (hb x) (NNReal.coe_nonneg _)).trans_eq (mul_comm _ _))
  have hσ₂ : MemLp σ 2 := by
    apply (memLp_two_iff_integrable_sq_norm hσ₁.aestronglyMeasurable).mpr
    apply (hσ₁.norm.const_mul (W*M)).mono' (hσ₁.aestronglyMeasurable.norm.pow 2)
    exact Filter.Eventually.of_forall fun x => by
      change ‖‖σ x‖ ^ 2‖ ≤ (W*M)*‖σ x‖
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
      exact mul_le_mul_of_nonneg_right (hσb x) (norm_nonneg (σ x))
  rw [weighted_pairKernel_energy hn i w hw f hσ₁ hσ₂
    (fun x => by simpa [σ, Complex.norm_real, Real.norm_eq_abs] using hσb x)]
  exact integral_nonneg fun ξ => mul_nonneg (Fourier.symbol_nonneg i ξ) (sq_nonneg _)

/-- Section 3 applied to the directional Bessel kernel. Growth and diagonal
testing are the remaining hypotheses on the density. -/
theorem weighted_pairKernel_testing (n : ℕ) (hn : 2 < n) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (i : Fin n) (w : E n → ℝ≥0) (ν : Measure (E n)) (G J B : ℝ),
    Measurable w → HasCompactSupport w → (∀ x, (w x : ℝ) ≤ B) →
    ν = volume.withDensity (fun x => ↑(w x)) → ν univ < ⊤ →
    0 ≤ G → 0 ≤ J → 0 ≤ B →
    (∀ x r, 0 < r → ν.real (Metric.ball x r) ≤ G * r^(n-2)) →
    (∀ S : Set (E n), MeasurableSet S →
      (∫ x in S, (∫ y in S, pairKernel i x y ∂ν) ∂ν) ≤ J * ν.real S) →
    ∀ f : E n → ℝ, Measurable f → (∃ b : ℝ, ∀ x, |f x| ≤ b) →
      (∫ x, (∫ y, pairKernel i x y * f y ∂ν)^2 ∂ν) ≤
        (C * (J + G * pairKernelConstant n))^2 * ∫ x, (f x)^2 ∂ν := by
  obtain ⟨C, hC, ht⟩ :=
    Direct.restrictedTesting n (n-2) (by omega) (by omega)
  refine ⟨C, hC, ?_⟩
  intro i w ν G J B hw hws hwb hν hfinite hG hJ hB hg htest
  have hwi : Integrable (fun x => (w x : ℝ)) := by
    refine ⟨hw.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖(w x : ℝ)‖ₑ) < ⊤
    simpa [hν, withDensity_apply _ MeasurableSet.univ, Real.eNorm_eq_ofReal] using hfinite
  refine ht (fun x => ↑(w x)) ν (pairKernel i) G (pairKernelConstant n) J B
    hw.coe_nnreal_ennreal hG (pairKernelConstant_nonneg hn) hJ hB
    (fun x => by simpa [ENNReal.ofReal] using
      (show w x ≤ B.toNNReal from by exact_mod_cast (hwb x).trans (Real.le_coe_toNNReal B)))
    (hws.comp_left ENNReal.coe_zero) hν hfinite (measurable_pairKernel i)
    (pairKernel_symm i) (pairKernel_self i) hg
    (fun _ _ => pairKernel_size hn i) (fun _ _ _ => pairKernel_regular hn i) ?_ htest
  intro f hf hfB
  obtain ⟨b, hb⟩ := hfB
  rw [hν]
  exact weighted_pairKernel_positive (by omega) i w hw hwi hB hwb f hf
    ((abs_nonneg (f 0)).trans (hb 0)) hb

end Mazya60.Bessel
#print axioms Mazya60.Bessel.weighted_pairKernel_energy
#print axioms Mazya60.Bessel.weighted_pairKernel_positive

#print axioms Mazya60.Bessel.weighted_pairKernel_testing
