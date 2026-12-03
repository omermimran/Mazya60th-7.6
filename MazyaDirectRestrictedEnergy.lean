import MazyaDirectBesselDensity
import MazyaDirectSobolevFourier
import MazyaConvolutionEnergy

/-! Fourier pairing of directional tests with integrable square-integrable densities. -/
open Set MeasureTheory FourierTransform
open scoped FourierTransform ComplexInnerProductSpace ENNReal

noncomputable section
namespace Mazya60.DirectTarget

/-- The adjoint Fourier multiplier acting on a Lebesgue density. -/
def adjointFrequency {n : ℕ} (i : Fin n) (σ : E n → ℂ) (ξ : E n) : ℂ :=
  star (derivativeMultiplier i ξ) * 𝓕 σ ξ

/-- The directional functional paired with a test equals the Fourier pairing
of its adjoint image with the Bessel operator applied to the test. -/
theorem integral_adjointFrequency_inner_of_integrable {n : ℕ} (i : Fin n) (u : Test n)
    {σ : E n → ℂ} (hσ : Integrable σ) :
    (∫ ξ : E n, ⟪adjointFrequency i σ ξ, 𝓕 (complexL u) ξ⟫) =
      ∫ x : E n, ⟪σ x, (D i u.1 x : ℂ)⟫ := by
  let g := complexTest (derivativeTest u i)
  calc
    _ = ∫ ξ : E n, ⟪𝓕 σ ξ, 𝓕 g ξ⟫ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ => by
        change ⟪adjointFrequency i σ ξ, 𝓕 (complexL u) ξ⟫ =
          ⟪𝓕 σ ξ, 𝓕 (complexTest (derivativeTest u i)) ξ⟫
        rw [fourier_complex_D_eq_multiplier]
        simp [adjointFrequency, RCLike.inner_apply, mul_assoc, mul_left_comm]
    _ = ∫ x : E n, ⟪σ x, g x⟫ :=
      Fourier.mixed_parseval hσ g
    _ = _ := rfl

theorem integral_adjointFrequency_inner {n : ℕ} (i : Fin n) (u : Test n)
    {σ : E n → ℂ} (hσ : Integrable σ) (_hσ₂ : MemLp σ 2) :
    (∫ ξ : E n, ⟪adjointFrequency i σ ξ, 𝓕 (complexL u) ξ⟫) =
      ∫ x : E n, ⟪σ x, (D i u.1 x : ℂ)⟫ :=
  integral_adjointFrequency_inner_of_integrable i u hσ

/-- The norm of the adjoint's Fourier image is the directional spectral energy. -/
theorem adjointFrequency_norm_sq {n : ℕ} (i : Fin n) (σ : E n → ℂ) (ξ : E n) :
    ‖adjointFrequency i σ ξ‖^2 = symbol i ξ * ‖𝓕 σ ξ‖^2 := by
  rw [adjointFrequency, norm_mul, norm_star, mul_pow, norm_derivativeMultiplier_sq]

theorem derivativeMultiplier_continuous {n : ℕ} (i : Fin n) :
    Continuous (derivativeMultiplier i) := by
  unfold derivativeMultiplier
  have hc : Continuous (fun ξ : E n => ((ξ i : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)
  have hn : Continuous (fun ξ : E n => (‖ξ‖ : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_norm
  refine continuous_const.mul hc |>.div
    (continuous_const.add (continuous_const.mul (hn.pow 2))) fun ξ => ?_
  have hp : 0 < 1 + 4 * Real.pi^2 * ‖ξ‖^2 := by positivity
  exact_mod_cast hp.ne'

theorem memLp_adjointFrequency {n : ℕ} (i : Fin n) {σ : E n → ℂ}
    (hσ : Integrable σ) (hσ₂ : MemLp σ 2) : MemLp (adjointFrequency i σ) 2 := by
  have hF : MemLp (𝓕 σ) 2 :=
    (Lp.memLp (𝓕 (hσ₂.toLp σ))).ae_eq
      (Fourier.fourier_integral_ae_eq_plancherel hσ hσ₂).symm
  have hm := derivativeMultiplier_continuous i
  refine (hF.norm.const_mul (1/2 : ℝ)).mono'
    (hm.star.aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun ξ => by
    have hs : ‖derivativeMultiplier i ξ‖^2 ≤ (1/2 : ℝ)^2 := by
      rw [norm_derivativeMultiplier_sq]
      change Fourier.symbol i ξ ≤ (1/2 : ℝ)^2
      rw [show (1/2 : ℝ)^2 = 1/4 by norm_num]
      exact Fourier.symbol_le_quarter i ξ
    have hb : ‖derivativeMultiplier i ξ‖ ≤ 1/2 :=
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hs
    rw [adjointFrequency, norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

private theorem inner_toLp_eq_integral {n : ℕ} {f g : E n → ℂ}
    (hf : MemLp f 2) (hg : MemLp g 2) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ ξ, ⟪f ξ, g ξ⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

private theorem sq_norm_toLp_eq_integral {n : ℕ} {f : E n → ℂ}
    (hf : MemLp f 2) :
    ‖hf.toLp f‖^2 = ∫ ξ, ‖f ξ‖^2 := by
  rw [@norm_sq_eq_re_inner ℂ, inner_toLp_eq_integral]
  simp_rw [inner_self_eq_norm_sq_to_K]
  simp_rw [← RCLike.ofReal_pow]
  rw [integral_ofReal, RCLike.ofReal_re]

/-- Cauchy–Schwarz bounds the directional functional by the spectral energy.
This proves one direction of the dual estimate for square-integrable densities. -/
theorem directional_pairing_le_spectral_energy_of_memLp {n : ℕ} (i : Fin n) (u : Test n)
    {σ : E n → ℂ} (hσ : Integrable σ) (hσ₂ : MemLp (adjointFrequency i σ) 2) :
    ‖∫ x : E n, ⟪σ x, (D i u.1 x : ℂ)⟫‖^2 ≤
      (∫ ξ : E n, symbol i ξ * ‖𝓕 σ ξ‖^2) * (energy u).toReal := by
  let f := adjointFrequency i σ
  let g (ξ : E n) : ℂ := 𝓕 (complexL u) ξ
  have hf : MemLp f 2 := hσ₂
  have hg : MemLp g 2 := (𝓕 (complexL u)).memLp 2
  have hg0 : 0 ≤ ∫ ξ, ‖g ξ‖^2 := integral_nonneg fun _ => sq_nonneg _
  have henergy : (energy u).toReal = ∫ ξ, ‖g ξ‖^2 := by
    rw [energy_eq_fourier_complex_L, ENNReal.toReal_ofReal hg0]
  have h := norm_inner_le_norm (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
  rw [inner_toLp_eq_integral hf hg, mul_pow, sq_norm_toLp_eq_integral hf,
    sq_norm_toLp_eq_integral hg] at hs
  rw [← integral_adjointFrequency_inner_of_integrable i u hσ, henergy]
  simpa only [f, g, adjointFrequency_norm_sq] using hs

theorem directional_pairing_le_spectral_energy {n : ℕ} (i : Fin n) (u : Test n)
    {σ : E n → ℂ} (hσ : Integrable σ) (hσ₂ : MemLp σ 2) :
    ‖∫ x : E n, ⟪σ x, (D i u.1 x : ℂ)⟫‖^2 ≤
      (∫ ξ : E n, symbol i ξ * ‖𝓕 σ ξ‖^2) * (energy u).toReal :=
  directional_pairing_le_spectral_energy_of_memLp i u hσ (memLp_adjointFrequency i hσ hσ₂)

private theorem norm_le_of_dense_real_pairing {n : ℕ}
    (H : Lp ℂ 2 (volume : Measure (E n))) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ u : Test n,
      let q := ⟪H, (complexL u).toLp 2 (volume : Measure (E n))⟫
      q.im = 0 ∧ ‖q‖ ≤ B * ‖(complexL u).toLp 2 (volume : Measure (E n))‖) :
    ‖H‖ ≤ B := by
  let μ : Measure (E n) := volume
  let ofReal := Complex.ofRealCLM.compLpL 2 μ
  let F (v : Lp ℝ 2 μ) : ℂ := ⟪H, ofReal v⟫
  have hF : Continuous F := (continuous_const.inner ofReal.continuous)
  have hnorm (v : Lp ℝ 2 μ) : ‖ofReal v‖ = ‖v‖ :=
    Complex.ofRealCLM.norm_compLp_of_isometry Complex.isometry_ofReal v
  have hreal (u : Test n) : ofReal ((realL u).toLp 2 μ) = (complexL u).toLp 2 μ := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL ((realL u).toLp 2 μ),
      (complexL u).coeFn_toLp 2 μ, (realL u).coeFn_toLp 2 μ] with x hx hx' hx''
    change ofReal ((realL u).toLp 2 μ) x = (complexL u).toLp 2 μ x
    rw [hx, hx', hx'', realL_apply, complexL_apply]
    rfl
  let S : Set (Lp ℝ 2 μ) := {v | (F v).im = 0 ∧ ‖F v‖ ≤ B * ‖v‖}
  have hclosed : IsClosed S :=
    (isClosed_eq (Complex.continuous_im.comp hF) continuous_const).inter
      (isClosed_le hF.norm (continuous_const.mul continuous_norm))
  have hall (v : Lp ℝ 2 μ) : v ∈ S := hclosed.closure_subset_iff.mpr
    (show range (fun u : Test n => (realL u).toLp 2 μ) ⊆ S from by
      rintro _ ⟨u, rfl⟩
      change (F _).im = 0 ∧ ‖F _‖ ≤ B * ‖(realL u).toLp 2 μ‖
      rw [← hnorm ((realL u).toLp 2 μ)]
      simpa only [F, hreal] using h u)
    (denseRange_realL_toLp n v)
  let w := Complex.imCLM.compLp H
  have him : (F w).im = -‖w‖^2 := by
    have hi := L2.integrable_inner (𝕜 := ℂ) H (ofReal w)
    have hIm : (∫ x : E n, ⟪H x, ofReal w x⟫ ∂μ).im =
        ∫ x : E n, (⟪H x, ofReal w x⟫ : ℂ).im ∂μ := (integral_im hi).symm
    dsimp only [F]
    rw [L2.inner_def, hIm, @norm_sq_eq_re_inner ℝ, L2.inner_def]
    change (∫ x : E n, (⟪H x, ofReal w x⟫ : ℂ).im ∂μ) =
      -(∫ x : E n, @inner ℝ ℝ _ (w x) (w x) ∂μ)
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL w, Complex.imCLM.coeFn_compLp H]
      with x hx hx'
    change ofReal w x = _ at hx
    change w x = (H x).im at hx'
    rw [hx]
    simp [RCLike.inner_apply, Complex.mul_im, hx', pow_two]
  have hzero : w = 0 := by
    have he : (F w).im = 0 := (hall w).1
    rw [him] at he
    exact norm_eq_zero.mp (by nlinarith)
  have hH : H = ofReal (Complex.reCLM.compLp H) := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (Complex.reCLM.compLp H),
      Complex.reCLM.coeFn_compLp H, Complex.imCLM.coeFn_compLp H, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)]
      with x hx hx' hi hz
    change ofReal (Complex.reCLM.compLp H) x = _ at hx
    change w x = (H x).im at hi
    rw [hzero] at hi
    rw [hx, hx']
    apply Complex.ext <;> simp [← hi, hz]
  have hb : ‖⟪H, H⟫‖ ≤ B * ‖H‖ := by
    have hh := (hall (Complex.reCLM.compLp H)).2
    rw [← hnorm (Complex.reCLM.compLp H)] at hh
    simpa only [F, ← hH] using hh
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hb
  by_cases h0 : ‖H‖ = 0
  · simpa [h0] using hB
  exact (mul_le_mul_iff_of_pos_right (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mp
    (by simpa [pow_two] using hb)

set_option maxHeartbeats 420000 in
/-- A uniform bound for the directional functional controls the spectral
energy of a real density in (L^1\cap L^2). -/
theorem spectral_energy_le_of_directional_pairing {n : ℕ} (i : Fin n) (σ : E n → ℝ)
    (hσ : Integrable (fun x => (σ x : ℂ))) (hσ₂ : MemLp (fun x => (σ x : ℂ)) 2)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u : Test n, |∫ x, σ x * D i u.1 x| ≤ B * Real.sqrt (energy u).toReal) :
    (∫ ξ : E n, symbol i ξ * ‖𝓕 (fun x => (σ x : ℂ)) ξ‖^2) ≤ B^2 := by
  let τ (x : E n) : ℂ := σ x
  let f := adjointFrequency i τ
  have hf : MemLp f 2 := memLp_adjointFrequency i hσ hσ₂
  let H : Lp ℂ 2 (volume : Measure (E n)) := 𝓕⁻ (hf.toLp f)
  have hH : 𝓕 H = hf.toLp f := fourier_fourierInv_eq _
  have hbound : ‖H‖ ≤ B := by
    apply norm_le_of_dense_real_pairing H B hB
    intro u
    have hpair : ⟪H, (complexL u).toLp 2 volume⟫ = (↑(∫ x, σ x * D i u.1 x) : ℂ) := by
      rw [← Lp.inner_fourier_eq, hH, SchwartzMap.toLp_fourier_eq]
      rw [L2.inner_def]
      calc
        _ = ∫ ξ : E n, ⟪adjointFrequency i τ ξ, 𝓕 (complexL u) ξ⟫ := by
          apply integral_congr_ae
          filter_upwards [hf.coeFn_toLp, (𝓕 (complexL u)).coeFn_toLp 2
            (volume : Measure (E n))] with ξ hξ hξ'
          rw [hξ, hξ']
        _ = _ := by
          rw [integral_adjointFrequency_inner i u hσ hσ₂, ← integral_complex_ofReal]
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => by
            simp [RCLike.inner_apply, mul_comm]
    have he : ‖(complexL u).toLp 2 (volume : Measure (E n))‖ =
        Real.sqrt (energy u).toReal := by
      have hsq := sq_norm_toLp_eq_integral ((complexL u).memLp 2)
      have hz : (energy u).toReal =
          ‖((complexL u).memLp 2 (volume : Measure (E n))).toLp (complexL u)‖^2 := by
        rw [hsq, energy_eq_fourier_complex_L, SchwartzMap.integral_norm_sq_fourier,
          ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
      rw [hz, Real.sqrt_sq (norm_nonneg _)]
      rfl
    simp only [hpair, Complex.ofReal_im, true_and, Complex.norm_real, Real.norm_eq_abs, he]
    exact h u
  have hsq := (sq_le_sq₀ (norm_nonneg H) hB).mpr hbound
  rw [← Lp.norm_fourier_eq H, hH, sq_norm_toLp_eq_integral hf] at hsq
  simpa only [f, τ, adjointFrequency_norm_sq] using hsq

end Mazya60.DirectTarget
#print axioms Mazya60.DirectTarget.integral_adjointFrequency_inner
#print axioms Mazya60.DirectTarget.adjointFrequency_norm_sq

#print axioms Mazya60.DirectTarget.memLp_adjointFrequency

#print axioms Mazya60.DirectTarget.directional_pairing_le_spectral_energy

#print axioms Mazya60.DirectTarget.spectral_energy_le_of_directional_pairing
