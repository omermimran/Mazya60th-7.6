import MazyaDirectSobolevFourier
import MazyaFourier

/-! Test calculus and unweighted energy bounds used in localization. -/
open MeasureTheory
open scoped ENNReal ContDiff FourierTransform BigOperators

noncomputable section
namespace Mazya60.DirectTarget

/-- Product of two concrete tests. -/
def mulTest {n : ℕ} (v u : Test n) : Test n :=
  ⟨v.1 * u.1, v.2.1.mul u.2.1, v.2.2.mul_right⟩

theorem D_mul {n : ℕ} (i : Fin n) {v u : E n → ℝ}
    (hv : Differentiable ℝ v) (hu : Differentiable ℝ u) (x : E n) :
    D i (v * u) x = v x * D i u x + u x * D i v x := by
  unfold D
  rw [((hv x).hasFDerivAt.mul (hu x).hasFDerivAt).fderiv]
  simp [mul_comm]

/-- A translate of a compactly supported smooth test. -/
def translateTest {n : ℕ} (v : Test n) (z : E n) : Test n :=
  ⟨fun x => v.1 (x-z), v.2.1.comp (contDiff_id.sub contDiff_const),
    v.2.2.comp_homeomorph (Homeomorph.subRight z)⟩

theorem D_translateTest {n : ℕ} (v : Test n) (i : Fin n) (z x : E n) :
    D i (translateTest v z).1 x = D i v.1 (x-z) := by
  have hd := (v.2.1.differentiable (by simp) (x-z)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z)
  change HasFDerivAt (translateTest v z).1 _ x at hd
  simp [D, hd.fderiv]

theorem L_mulTest {n : ℕ} (v u : Test n) (x : E n) :
    L (mulTest v u).1 x =
      v.1 x * L u.1 x - 2 * (∑ j : Fin n, D j v.1 x * D j u.1 x) -
        u.1 x * ∑ j : Fin n, D j (D j v.1) x := by
  have hv := v.2.1.differentiable (by simp)
  have hu := u.2.1.differentiable (by simp)
  have hvd (j : Fin n) : Differentiable ℝ (D j v.1) :=
    (derivativeTest v j).2.1.differentiable (by simp)
  have hud (j : Fin n) : Differentiable ℝ (D j u.1) :=
    (derivativeTest u j).2.1.differentiable (by simp)
  have hsecond (j : Fin n) : D j (D j (mulTest v u).1) x =
      v.1 x * D j (D j u.1) x + 2 * (D j v.1 x * D j u.1 x) +
        u.1 x * D j (D j v.1) x := by
    have hfirst : D j (mulTest v u).1 = v.1 * D j u.1 + u.1 * D j v.1 :=
      funext (D_mul j hv hu)
    rw [hfirst]
    have hp := ((hv.mul (hud j) x).hasFDerivAt.add
      (hu.mul (hvd j) x).hasFDerivAt).fderiv
    change fderiv ℝ (v.1 * D j u.1 + u.1 * D j v.1) x (EuclideanSpace.single j 1) = _
    rw [hp, ContinuousLinearMap.add_apply]
    change D j (v.1 * D j u.1) x + D j (u.1 * D j v.1) x = _
    rw [D_mul j hv (hud j), D_mul j hu (hvd j)]
    ring
  have hm : (mulTest v u).1 x = v.1 x * u.1 x := rfl
  simp only [L, hm, hsecond, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The square-integral norms of the test and its first derivatives are controlled by the energy. -/
theorem test_and_firstDerivative_norm_bound {n : ℕ} (u : Test n) :
    (∫ x : E n, (u.1 x)^2) ≤ (energy u).toReal ∧
      ∀ j : Fin n, (∫ x : E n, (D j u.1 x)^2) ≤ (energy u).toReal / 4 := by
  have hE : (energy u).toReal = ∫ ξ : E n, ‖𝓕 (complexL u) ξ‖^2 := by
    rw [energy_eq_fourier_complex_L, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hLp (f : SchwartzMap (E n) ℂ) : Integrable (fun ξ => ‖𝓕 f ξ‖^2) :=
    (memLp_two_iff_integrable_sq_norm ((𝓕 f).memLp 2).aestronglyMeasurable).mp
      ((𝓕 f).memLp 2)
  constructor
  · calc
      _ = ∫ ξ : E n, ‖𝓕 (complexTest u) ξ‖^2 := by
        rw [SchwartzMap.integral_norm_sq_fourier]
        simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ _ := by
        rw [hE]
        apply integral_mono (hLp (complexTest u)) (hLp (complexL u))
        intro ξ
        change ‖𝓕 (complexTest u) ξ‖^2 ≤ ‖𝓕 (complexL u) ξ‖^2
        rw [fourier_complex_L, norm_mul]
        have hs : (1 + 4 * (Real.pi : ℂ)^2 * (‖ξ‖ : ℂ)^2) =
            ((1 + 4 * Real.pi^2 * ‖ξ‖^2 : ℝ) : ℂ) := by push_cast; rfl
        have hpos : 0 ≤ 4 * Real.pi^2 * ‖ξ‖^2 := by positivity
        rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := (1 : ℝ)) hpos) (norm_nonneg (𝓕 (complexTest u) ξ)))
  · intro j
    let v := derivativeTest u j
    calc
      _ = ∫ ξ : E n, ‖𝓕 (complexTest v) ξ‖^2 := by
        rw [SchwartzMap.integral_norm_sq_fourier]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          change (D j u.1 x)^2 = ‖((D j u.1 x : ℝ) : ℂ)‖^2
          simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ _ := by
        rw [hE, div_eq_mul_inv, mul_comm, ← integral_const_mul]
        apply integral_mono (hLp (complexTest v)) ((hLp (complexL u)).const_mul _)
        intro ξ
        change ‖𝓕 (complexTest (derivativeTest u j)) ξ‖^2 ≤ (4:ℝ)⁻¹ * ‖𝓕 (complexL u) ξ‖^2
        rw [fourier_complex_D_eq_multiplier, norm_mul, mul_pow, norm_derivativeMultiplier_sq]
        have hq : symbol j ξ ≤ (4:ℝ)⁻¹ := by
          change Fourier.symbol j ξ ≤ (4:ℝ)⁻¹
          simpa [one_div] using Fourier.symbol_le_quarter j ξ
        exact mul_le_mul_of_nonneg_right hq (sq_nonneg _)

/-- The unweighted profile controlling the cutoff product. -/
def energyProfile {n : ℕ} (u : Test n) (x : E n) : ℝ :=
  (L u.1 x)^2 + (u.1 x)^2 + ∑ j : Fin n, (D j u.1 x)^2

theorem energyProfile_nonneg {n : ℕ} (u : Test n) (x : E n) :
    0 ≤ energyProfile u x := by
  unfold energyProfile
  positivity

theorem energyProfile_continuous {n : ℕ} (u : Test n) : Continuous (energyProfile u) := by
  have hL : Continuous (L u.1) := by
    have h := Complex.continuous_re.comp (complexL u).continuous
    simpa only [Function.comp_def, complexL_apply, Complex.ofReal_re] using h
  have hD (j : Fin n) : Continuous (D j u.1) := (derivativeTest u j).2.1.continuous
  exact ((hL.pow 2).add (u.2.1.continuous.pow 2)).add
    (continuous_finsetSum _ fun j _ => (hD j).pow 2)

private theorem integral_sq_of_schwartz {n : ℕ} {f : E n → ℝ} (g : SchwartzMap (E n) ℂ)
    (hg : ∀ x, g x = (f x : ℂ)) : Integrable (fun x => (f x)^2) := by
  have hl := g.memLp 2 (volume : Measure (E n))
  have hi := (memLp_two_iff_integrable_sq_norm hl.aestronglyMeasurable).mp hl
  apply hi.congr
  exact Filter.Eventually.of_forall fun x => by
    dsimp
    rw [hg, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem energyProfile_lintegral_le {n : ℕ} (u : Test n) :
    (∫⁻ x, ENNReal.ofReal (energyProfile u x)) ≤
      ENNReal.ofReal (2 + (n:ℝ)/4) * energy u := by
  have hL := integral_sq_of_schwartz (complexL u) (complexL_apply u)
  have hU := integral_sq_of_schwartz (complexTest u) (complexTest_apply u)
  have hD (j : Fin n) : Integrable (fun x => (D j u.1 x)^2) :=
    integral_sq_of_schwartz (complexTest (derivativeTest u j)) (complexTest_apply (derivativeTest u j))
  have hsum : Integrable (fun x => ∑ j : Fin n, (D j u.1 x)^2) :=
    integrable_finsetSum _ fun j _ => hD j
  have hF : Integrable (energyProfile u) := (hL.add hU).add hsum
  have he : (∫ x, (L u.1 x)^2) = (energy u).toReal := by
    rw [energy_eq_fourier_complex_L, SchwartzMap.integral_norm_sq_fourier]
    simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  obtain ⟨hu, hd⟩ := test_and_firstDerivative_norm_bound u
  have hi : (∫ x, energyProfile u x) ≤ (2 + (n:ℝ)/4) * (energy u).toReal := by
    unfold energyProfile
    have h1 : (∫ x, ((L u.1 x)^2 + (u.1 x)^2) + ∑ j : Fin n, (D j u.1 x)^2) =
        (∫ x, (L u.1 x)^2 + (u.1 x)^2) + ∫ x, ∑ j : Fin n, (D j u.1 x)^2 :=
      integral_add (hL.add hU) hsum
    rw [h1, integral_add hL hU, integral_finsetSum _ (fun j _ => hD j), he]
    have hd' : (∑ j : Fin n, ∫ x, (D j u.1 x)^2) ≤
        (n:ℝ) * ((energy u).toReal / 4) := by
      calc
        _ ≤ ∑ _j : Fin n, (energy u).toReal / 4 :=
          Finset.sum_le_sum fun j _ => hd j
        _ = _ := by simp
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hF
    (Filter.Eventually.of_forall (energyProfile_nonneg u))]
  refine (ENNReal.ofReal_le_ofReal hi).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (energy_lt_top u).ne]

theorem L_translateTest {n : ℕ} (v : Test n) (z x : E n) :
    L (translateTest v z).1 x = L v.1 (x-z) := by
  unfold L
  have h (j : Fin n) : D j (D j (translateTest v z).1) x = D j (D j v.1) (x-z) := by
    rw [show D j (translateTest v z).1 = (translateTest (derivativeTest v j) z).1 from
      funext (D_translateTest v j z)]
    exact D_translateTest (derivativeTest v j) j z x
  rw [show (translateTest v z).1 x = v.1 (x-z) from rfl]
  simp only [h]

theorem energyProfile_translateTest {n : ℕ} (v : Test n) (z x : E n) :
    energyProfile (translateTest v z) x = energyProfile v (x-z) := by
  simp only [energyProfile, L_translateTest, D_translateTest]
  rfl

/-- A pointwise product estimate that can be integrated over both the
test variable and the position of the cutoff. -/
theorem L_mulTest_sq_le {n : ℕ} (v u : Test n) (x : E n) :
    (L (mulTest v u).1 x)^2 ≤ 21 * energyProfile v x * energyProfile u x := by
  let P := energyProfile v x
  let Q := energyProfile u x
  let a := v.1 x * L u.1 x
  let b := ∑ j : Fin n, D j v.1 x * D j u.1 x
  let c := u.1 x * ∑ j : Fin n, D j (D j v.1) x
  have hsum (w : Test n) : 0 ≤ ∑ j : Fin n, (D j w.1 x)^2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hfirst (w : Test n) : (w.1 x)^2 ≤ energyProfile w x := by
    unfold energyProfile
    linarith [hsum w, sq_nonneg (L w.1 x)]
  have hsecond (w : Test n) : (L w.1 x)^2 ≤ energyProfile w x := by
    unfold energyProfile
    linarith [hsum w, sq_nonneg (w.1 x)]
  have hsumle (w : Test n) : (∑ j : Fin n, (D j w.1 x)^2) ≤ energyProfile w x := by
    unfold energyProfile
    linarith [sq_nonneg (L w.1 x), sq_nonneg (w.1 x)]
  have ha : a^2 ≤ P*Q := by
    dsimp [a]
    rw [mul_pow]
    exact mul_le_mul (hfirst v) (hsecond u) (sq_nonneg _) (energyProfile_nonneg _ _)
  have hb : b^2 ≤ P*Q :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => D j v.1 x)
      (fun j => D j u.1 x)).trans
        (mul_le_mul (hsumle v) (hsumle u) (hsum u) (energyProfile_nonneg _ _))
  have hc : c^2 ≤ 2*(P*Q) := by
    have hd : (∑ j : Fin n, D j (D j v.1) x) = v.1 x - L v.1 x := by simp [L]
    dsimp [c]
    rw [mul_pow, hd]
    have hs : (v.1 x - L v.1 x)^2 ≤ 2*P := by
      dsimp [P]
      unfold energyProfile
      nlinarith [hsum v, sq_nonneg (v.1 x + L v.1 x)]
    have h := mul_le_mul (hfirst u) hs (sq_nonneg _) (energyProfile_nonneg u x)
    simpa [mul_left_comm, mul_comm, mul_assoc] using h
  rw [L_mulTest]
  change (a-2*b-c)^2 ≤ 21*P*Q
  nlinarith only [ha, hb, hc, sq_nonneg (a+2*b), sq_nonneg (a+c), sq_nonneg (2*b-c)]

end Mazya60.DirectTarget
#print axioms Mazya60.DirectTarget.L_mulTest
#print axioms Mazya60.DirectTarget.test_and_firstDerivative_norm_bound

#print axioms Mazya60.DirectTarget.energyProfile_lintegral_le

#print axioms Mazya60.DirectTarget.L_mulTest_sq_le
