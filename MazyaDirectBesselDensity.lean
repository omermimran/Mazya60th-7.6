import MazyaDirectSobolevFourier
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! The inhomogeneous Bessel operator acting continuously on Schwartz space. -/
open Set MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap ContDiff FourierTransform RealInnerProductSpace BigOperators

noncomputable section
namespace Mazya60.DirectTarget

/-- Coordinate derivative as a continuous endomorphism of Schwartz space. -/
def schwartzD {n : ℕ} (i : Fin n) : 𝓢(E n, ℂ) →L[ℝ] 𝓢(E n, ℂ) :=
  SchwartzMap.evalCLM ℝ (E n) ℂ (EuclideanSpace.single i 1) ∘L
    SchwartzMap.fderivCLM ℝ (E n) ℂ

/-- The Bessel operator on complex Schwartz functions. -/
def schwartzL (n : ℕ) : 𝓢(E n, ℂ) →L[ℝ] 𝓢(E n, ℂ) :=
  ContinuousLinearMap.id ℝ _ - ∑ i : Fin n, (schwartzD i).comp (schwartzD i)

theorem schwartzD_complexTest {n : ℕ} (u : Test n) (i : Fin n) :
    schwartzD i (complexTest u) = complexTest (derivativeTest u i) := by
  ext x
  exact complexTest_lineDeriv u i x

theorem schwartzL_complexTest {n : ℕ} (u : Test n) :
    schwartzL n (complexTest u) = complexL u := by
  simp only [schwartzL, complexL, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, schwartzD_complexTest]

private theorem fourier_schwartzD {n : ℕ} (i : Fin n) (f : 𝓢(E n, ℂ)) (ξ : E n) :
    𝓕 (schwartzD i f) ξ =
      (2 * Real.pi * Complex.I) * ((ξ i : ℝ) : ℂ) * 𝓕 f ξ := by
  let v : E n := EuclideanSpace.single i 1
  have hv : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  have h := DFunLike.congr_fun (SchwartzMap.fourier_lineDerivOp_eq f v) ξ
  rw [SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply hv] at h
  change 𝓕 (schwartzD i f) ξ = _ at h
  simpa [v, EuclideanSpace.inner_single_right, Complex.real_smul, mul_assoc] using h

/-- The strictly positive Bessel symbol. -/
def besselPolynomial {n : ℕ} (ξ : E n) : ℝ := 1 + 4 * Real.pi^2 * ‖ξ‖^2

theorem besselPolynomial_pos {n : ℕ} (ξ : E n) : 0 < besselPolynomial ξ := by
  unfold besselPolynomial
  positivity

theorem fourier_schwartzL {n : ℕ} (f : 𝓢(E n, ℂ)) (ξ : E n) :
    𝓕 (schwartzL n f) ξ = (besselPolynomial ξ : ℂ) * 𝓕 f ξ := by
  have hh (i : Fin n) :
      𝓕 (schwartzD i (schwartzD i f)) ξ =
        -(4 * (Real.pi : ℂ)^2 * ((ξ i : ℝ) : ℂ)^2 * 𝓕 f ξ) := by
    rw [fourier_schwartzD, fourier_schwartzD]
    linear_combination
      (4 * (Real.pi : ℂ)^2 * ((ξ i : ℝ) : ℂ)^2 * 𝓕 f ξ) * Complex.I_sq
  simp only [schwartzL, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    FourierTransform.fourier_sub, FourierTransform.fourier_sum,
    SchwartzMap.sub_apply, SchwartzMap.sum_apply, hh, Finset.sum_neg_distrib, sub_neg_eq_add]
  have hs : (‖ξ‖ : ℂ)^2 = ∑ j : Fin n, ((ξ j : ℝ) : ℂ)^2 := by
    exact_mod_cast EuclideanSpace.real_norm_sq_eq ξ
  unfold besselPolynomial
  push_cast
  rw [hs]
  simp only [add_mul, Finset.mul_sum, Finset.sum_mul]
  ring

private theorem contDiff_besselPolynomial {n : ℕ} :
    ContDiff ℝ ∞ (besselPolynomial : E n → ℝ) :=
  contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))

set_option maxHeartbeats 450000 in
private theorem invFourier_mem_range_schwartzL {n : ℕ} (f : 𝓢(E n, ℂ))
    (hf : HasCompactSupport (f : E n → ℂ)) :
    (𝓕⁻ f : 𝓢(E n, ℂ)) ∈ range (schwartzL n) := by
  let g (x : E n) := ((besselPolynomial x)⁻¹ : ℝ) • f x
  have hgs : HasCompactSupport g := hf.smul_left (f := fun x : E n => (besselPolynomial x)⁻¹)
  have hgd : ContDiff ℝ ∞ g :=
    (contDiff_besselPolynomial.inv (fun x => (besselPolynomial_pos x).ne')).smul
      (f.smooth ⊤)
  let G := hgs.toSchwartzMap hgd
  refine ⟨𝓕⁻ G, ?_⟩
  apply (show Function.Injective (𝓕 : 𝓢(E n, ℂ) → 𝓢(E n, ℂ)) from
    Function.LeftInverse.injective fourierInv_fourier_eq)
  ext ξ
  rw [fourier_schwartzL, fourier_fourierInv_eq, fourier_fourierInv_eq]
  change (besselPolynomial ξ : ℂ) * (((besselPolynomial ξ)⁻¹ : ℝ) • f ξ) = f ξ
  rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
  exact_mod_cast (besselPolynomial_pos ξ).ne'

theorem denseRange_schwartzL (n : ℕ) : DenseRange (schwartzL n) := by
  have hd : DenseRange (𝓕⁻ : 𝓢(E n, ℂ) → 𝓢(E n, ℂ)) :=
    (Function.RightInverse.surjective fourierInv_fourier_eq).denseRange
  exact hd.dense_of_mapsTo continuous_fourierInv SchwartzMap.dense_hasCompactSupport
    (fun f hf => invFourier_mem_range_schwartzL f hf)

/-- Bessel images of compactly supported complex Schwartz functions are dense in Lebesgue L². -/
theorem dense_schwartzL_compactSupport_toLp (n : ℕ) :
    Dense ((fun f : 𝓢(E n, ℂ) => (schwartzL n f).toLp 2 volume) ''
      {f : 𝓢(E n, ℂ) | HasCompactSupport (f : E n → ℂ)}) := by
  let toLp := SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (E n))
  have hd : DenseRange toLp := SchwartzMap.denseRange_toLpCLM (by simp)
  exact (hd.comp (denseRange_schwartzL n) toLp.continuous).dense_image
    (toLp.continuous.comp (schwartzL n).continuous) SchwartzMap.dense_hasCompactSupport

/-- The real part of a compactly supported Schwartz function is a concrete test. -/
def realPartTest {n : ℕ} (f : 𝓢(E n, ℂ)) (hf : HasCompactSupport (f : E n → ℂ)) :
    Test n :=
  ⟨fun x => (f x).re, Complex.reCLM.contDiff.comp (f.smooth ⊤),
    hf.comp_left Complex.reCLM.map_zero⟩

private theorem re_schwartzD {n : ℕ} (j : Fin n) (f : 𝓢(E n, ℂ)) (x : E n) :
    (schwartzD j f x).re = D j (fun y => (f y).re) x := by
  have h := Complex.reCLM.hasFDerivAt.comp x (f.hasFDerivAt x)
  change HasFDerivAt (fun y => (f y).re) _ x at h
  rw [D, h.fderiv]
  rfl

theorem re_schwartzL {n : ℕ} (f : 𝓢(E n, ℂ)) (x : E n) :
    (schwartzL n f x).re = L (fun y => (f y).re) x := by
  simp only [schwartzL, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, SchwartzMap.sub_apply,
    SchwartzMap.sum_apply, Complex.sub_re, Complex.re_sum, L]
  simp only [re_schwartzD]

/-- The real-valued Schwartz representative of the Bessel operator on the concrete test. -/
def realL {n : ℕ} (u : Test n) : 𝓢(E n, ℝ) :=
  (complexL u).postcompCLM Complex.reCLM

@[simp] theorem realL_apply {n : ℕ} (u : Test n) (x : E n) :
    realL u x = L u.1 x := by
  simp [realL, SchwartzMap.postcompCLM_apply]

/-- Density of the real test images used in the manuscript's duality argument. -/
theorem denseRange_realL_toLp (n : ℕ) :
    DenseRange (fun u : Test n => (realL u).toLp 2 volume) := by
  let re := Complex.reCLM.compLpL 2 (volume : Measure (E n))
  let ofReal := Complex.ofRealCLM.compLpL 2 (volume : Measure (E n))
  have hr : Function.Surjective re := by
    intro v
    refine ⟨ofReal v, Lp.ext ?_⟩
    filter_upwards [Complex.reCLM.coeFn_compLpL (ofReal v),
      Complex.ofRealCLM.coeFn_compLpL v] with x hx hy
    change re (ofReal v) x = v x
    rw [hx, hy]
    exact Complex.ofReal_re _
  apply hr.denseRange.dense_of_mapsTo re.continuous
    (dense_schwartzL_compactSupport_toLp n)
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨realPartTest f hf, Lp.ext ?_⟩
  filter_upwards [(realL (realPartTest f hf)).coeFn_toLp 2 (volume : Measure (E n)),
    (schwartzL n f).coeFn_toLp 2 (volume : Measure (E n)),
    Complex.reCLM.coeFn_compLpL ((schwartzL n f).toLp 2 (volume : Measure (E n)))]
    with x hreal hcomplex hre
  change (realL (realPartTest f hf)).toLp 2 volume x =
    re ((schwartzL n f).toLp 2 volume) x
  rw [hreal, hre, hcomplex, realL_apply]
  exact (re_schwartzL f x).symm

end Mazya60.DirectTarget
#print axioms Mazya60.DirectTarget.schwartzL_complexTest
#print axioms Mazya60.DirectTarget.fourier_schwartzL

#print axioms Mazya60.DirectTarget.dense_schwartzL_compactSupport_toLp

#print axioms Mazya60.DirectTarget.denseRange_realL_toLp
