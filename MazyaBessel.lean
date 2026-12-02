import Mathlib

/-!
# Mazya 60: scalar Bessel-kernel estimates

We prove the inverse-Gaussian integral and its convergence, and transfer
pointwise heat-integrand estimates to bounds on the integrated kernel.
The actual heat kernel's second directional derivative is represented by
an explicit scalar formula below. Identifying this formula with the
spatial derivative, differentiating under the integral, and identifying
its Fourier multiplier are separate tasks.
-/

open Set MeasureTheory
noncomputable section
namespace Mazya60.Bessel

/-- The algebra for the substitution t = 1/s. -/
theorem inverse_gaussian_algebra (a b s : ℝ) (hs : 0 < s) :
    s ^ (-(a + 1)) * Real.exp (-(b / s)) =
      s ^ (-2 : ℝ) * ((s ^ (-1 : ℝ)) ^ (a - 1) *
        Real.exp (-(b * s ^ (-1 : ℝ)))) := by
  have hp : s ^ (-2 : ℝ) * (s ^ (-1 : ℝ)) ^ (a - 1) =
      s ^ (-(a + 1)) := by
    rw [← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    congr 1
    ring
  have he : b / s = b * s ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  rw [he, ← hp]
  ring

/-- Exact inverse-Gaussian integral. The exponent a is positive. -/
theorem inverse_gaussian_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ s : ℝ in Ioi 0, s ^ (-(a + 1)) * Real.exp (-(b / s))) =
      (1 / b) ^ a * Real.Gamma a := by
  let g : ℝ → ℝ := fun t => t ^ (a - 1) * Real.exp (-(b * t))
  have hsub := integral_comp_rpow_Ioi g (p := (-1 : ℝ)) (by norm_num)
  have hsub' : (∫ s : ℝ in Ioi 0, s ^ (-2 : ℝ) * g (s ^ (-1 : ℝ))) =
      ∫ t : ℝ in Ioi 0, g t := by
    simpa only [abs_neg, abs_one, one_mul, smul_eq_mul,
      show (-1 : ℝ) - 1 = -2 by norm_num] using hsub
  calc
    _ = ∫ s : ℝ in Ioi 0, s ^ (-2 : ℝ) * g (s ^ (-1 : ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      exact inverse_gaussian_algebra a b s hs
    _ = ∫ t : ℝ in Ioi 0, g t := hsub'
    _ = _ := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb

/-- Integrability of the scaled Gamma density. -/
theorem scaled_gamma_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-(b * t)))
      (Ioi 0) volume := by
  let g : ℝ → ℝ := fun t => Real.exp (-t) * t ^ (a - 1)
  have hg : IntegrableOn g (Ioi 0) volume := Real.GammaIntegral_convergent ha
  have hscaled : IntegrableOn (fun t : ℝ => g (b * t)) (Ioi 0) volume := by
    apply (integrableOn_Ioi_comp_mul_left_iff g 0 hb).mpr
    simpa only [mul_zero] using hg
  have hc := hscaled.const_mul ((b ^ (a - 1))⁻¹)
  apply IntegrableOn.congr_fun hc _ measurableSet_Ioi
  intro t ht
  change (b ^ (a - 1))⁻¹ * (Real.exp (-(b * t)) * (b * t) ^ (a - 1)) =
    t ^ (a - 1) * Real.exp (-(b * t))
  rw [Real.mul_rpow hb.le (le_of_lt ht)]
  have hb' : b ^ (a - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hb _)
  field_simp [hb'] <;> ring

/-- The inverse-Gaussian integrand is genuinely integrable. -/
theorem inverse_gaussian_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun s : ℝ => s ^ (-(a + 1)) * Real.exp (-(b / s)))
      (Ioi 0) volume := by
  let g : ℝ → ℝ := fun t => t ^ (a - 1) * Real.exp (-(b * t))
  have hsub := (integrableOn_Ioi_comp_rpow_iff' g (p := (-1 : ℝ))
    (by norm_num)).mpr (scaled_gamma_integrable ha hb)
  have hsub' : IntegrableOn (fun s : ℝ => s ^ (-2 : ℝ) * g (s ^ (-1 : ℝ)))
      (Ioi 0) volume := by
    simpa only [smul_eq_mul, show (-1 : ℝ) - 1 = -2 by norm_num] using hsub
  apply hsub'.congr_fun _ measurableSet_Ioi
  intro s hs
  exact (inverse_gaussian_algebra a b s hs).symm

/-- The Gaussian majorant used for the integrated heat kernel. -/
def majorant (a r s : ℝ) : ℝ :=
  s ^ (-(a + 1)) * Real.exp (-(r ^ 2 / 8 / s))

/-- Radial scaling of the majorant. -/
theorem majorant_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ s : ℝ in Ioi 0, majorant a r s) =
      (8 : ℝ) ^ a * Real.Gamma a * r ^ (-2 * a) := by
  have hb : 0 < r ^ 2 / 8 := by positivity
  unfold majorant
  rw [inverse_gaussian_integral ha hb]
  have he : 1 / (r ^ 2 / 8) = 8 * (r ^ 2)⁻¹ := by
    field_simp [ne_of_gt hr] <;> ring
  rw [he, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8)
    (inv_nonneg.mpr (sq_nonneg r)), Real.inv_rpow (sq_nonneg r)]
  have hp : (r ^ 2) ^ a = r ^ (2 * a) := by
    simpa using (Real.rpow_natCast_mul hr.le 2 a).symm
  rw [hp, ← Real.rpow_neg hr.le]
  ring

/-- Transfer an integrand estimate to the integrated kernel.
    F need only be integrable on the positive half-line. -/
theorem integrated_kernel_bound (F : ℝ → ℝ)
    (hF : IntegrableOn F (Ioi 0) volume) {a r C : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hC : 0 ≤ C)
    (hbound : ∀ s > 0, abs (F s) ≤ C * majorant a r s) :
    abs (∫ s : ℝ in Ioi 0, F s) ≤
      C * ((8 : ℝ) ^ a * Real.Gamma a) * r ^ (-2 * a) := by
  have hm : IntegrableOn (majorant a r) (Ioi 0) volume := by
    exact inverse_gaussian_integrable ha (by positivity : 0 < r ^ 2 / 8)
  calc
    _ ≤ ∫ s : ℝ in Ioi 0, abs (F s) := abs_integral_le_integral_abs
    _ ≤ ∫ s : ℝ in Ioi 0, C * majorant a r s :=
      setIntegral_mono_on hF.abs (hm.const_mul C) measurableSet_Ioi hbound
    _ = _ := by rw [integral_const_mul, majorant_integral ha hr]; ring

/-- The dimension-n, order-j estimate (j = 0 or 1 in the application). -/
theorem dimension_bound (n j : ℕ) (hn : 2 < n) (F : ℝ → ℝ)
    (hF : IntegrableOn F (Ioi 0) volume) {r C : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C)
    (hbound : ∀ s > 0, abs (F s) ≤
      C * majorant (((n : ℝ) + j - 2) / 2) r s) :
    abs (∫ s : ℝ in Ioi 0, F s) ≤
      C * ((8 : ℝ) ^ (((n : ℝ) + j - 2) / 2) *
        Real.Gamma (((n : ℝ) + j - 2) / 2)) *
      r ^ (2 - (n : ℝ) - j) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have ha : 0 < ((n : ℝ) + j - 2) / 2 := by linarith
  have h := integrated_kernel_bound F hF ha hr hC hbound
  have he : -2 * (((n : ℝ) + j - 2) / 2) = 2 - (n : ℝ) - j := by ring
  rw [he] at h
  exact h

/-- Absorb a first-degree polynomial into a Gaussian with twice its width. -/
theorem gaussian_absorption {z : ℝ} (hz : 0 ≤ z) :
    (1 / 2 + 2 * z) * Real.exp (-2 * z) ≤ 2 * Real.exp (-z) := by
  have he : 1 / 2 + 2 * z ≤ 2 * Real.exp z := by
    linarith [Real.add_one_le_exp z]
  calc
    _ ≤ (2 * Real.exp z) * Real.exp (-2 * z) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      rw [show z + -2 * z = -z by ring]

/-- The scalar formula for minus s exp(-s) times the second directional
    derivative of the heat kernel, with its constant c = (4π)^(-n/2).
    r denotes the Euclidean radius, q the distinguished coordinate. -/
def secondIntegrand (n : ℕ) (r q s : ℝ) : ℝ :=
  (4 * Real.pi) ^ (-(n : ℝ) / 2) * s ^ (-(n : ℝ) / 2) *
    (1 / 2 - q ^ 2 / (4 * s)) * Real.exp (-s - r ^ 2 / (4 * s))

/-- A pointwise Gaussian bound for the explicit second derivative formula. -/
theorem second_integrand_bound (n : ℕ) {r q s : ℝ}
    (hs : 0 < s) (hq : q ^ 2 ≤ r ^ 2) :
    abs (secondIntegrand n r q s) ≤
      (2 * (4 * Real.pi) ^ (-(n : ℝ) / 2)) *
        majorant (((n : ℝ) - 2) / 2) r s := by
  let z : ℝ := r ^ 2 / 8 / s
  let c : ℝ := (4 * Real.pi) ^ (-(n : ℝ) / 2)
  let p : ℝ := s ^ (-(n : ℝ) / 2)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq0 : 0 ≤ q ^ 2 / (4 * s) := by positivity
  have hqz : q ^ 2 / (4 * s) ≤ 2 * z := by
    calc
      _ ≤ r ^ 2 / (4 * s) := div_le_div_of_nonneg_right hq (by positivity)
      _ = _ := by dsimp [z]; field_simp [ne_of_gt hs] <;> ring
  have hpoly : abs (1 / 2 - q ^ 2 / (4 * s)) ≤ 1 / 2 + 2 * z := by
    apply abs_le.mpr
    constructor <;> linarith
  have hexp : Real.exp (-s - r ^ 2 / (4 * s)) ≤ Real.exp (-2 * z) := by
    apply Real.exp_le_exp.mpr
    have he : r ^ 2 / (4 * s) = 2 * z := by dsimp [z]; field_simp [ne_of_gt hs] <;> ring
    rw [he]
    linarith
  have hsmall : abs (1 / 2 - q ^ 2 / (4 * s)) *
      Real.exp (-s - r ^ 2 / (4 * s)) ≤ 2 * Real.exp (-z) := by
    exact (mul_le_mul hpoly hexp (Real.exp_pos _).le (by linarith)).trans
      (gaussian_absorption hz)
  have hfactor : abs (secondIntegrand n r q s) =
      c * p * (abs (1 / 2 - q ^ 2 / (4 * s)) *
        Real.exp (-s - r ^ 2 / (4 * s))) := by
    unfold secondIntegrand
    change abs (c * p * (1 / 2 - q ^ 2 / (4 * s)) *
      Real.exp (-s - r ^ 2 / (4 * s))) = _
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hp,
      abs_of_nonneg (Real.exp_pos _).le]
    ring
  calc
    _ = _ := hfactor
    _ ≤ c * p * (2 * Real.exp (-z)) :=
      mul_le_mul_of_nonneg_left hsmall (mul_nonneg hc hp)
    _ = _ := by
      unfold majorant
      have he : -(((n : ℝ) - 2) / 2 + 1) = -(n : ℝ) / 2 := by ring
      rw [he]
      dsimp [c, p, z]
      ring

/-- Convergence of the explicit kernel formula away from r = 0. -/
theorem second_integrand_integrable (n : ℕ) (hn : 2 < n) {r q : ℝ}
    (hr : 0 < r) (hq : q ^ 2 ≤ r ^ 2) :
    IntegrableOn (secondIntegrand n r q) (Ioi 0) volume := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < ((n : ℝ) - 2) / 2 := by linarith
  have hm : IntegrableOn (majorant (((n : ℝ) - 2) / 2) r) (Ioi 0) volume :=
    inverse_gaussian_integrable ha (by positivity : 0 < r ^ 2 / 8)
  have hi := hm.const_mul (2 * (4 * Real.pi) ^ (-(n : ℝ) / 2))
  have hmeas : Measurable (secondIntegrand n r q) := by
    unfold secondIntegrand
    fun_prop
  refine hi.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs]
  exact second_integrand_bound n hs hq

/-- The explicit scalar kernel (defined by its heat representation). -/
def scalarKernel (n : ℕ) (r q : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi 0, secondIntegrand n r q s

/-- Size estimate for the explicit scalar kernel; no assumed integrability. -/
theorem scalar_kernel_size (n : ℕ) (hn : 2 < n) {r q : ℝ}
    (hr : 0 < r) (hq : q ^ 2 ≤ r ^ 2) :
    abs (scalarKernel n r q) ≤
      (2 * (4 * Real.pi) ^ (-(n : ℝ) / 2)) *
        ((8 : ℝ) ^ (((n : ℝ) - 2) / 2) *
          Real.Gamma (((n : ℝ) - 2) / 2)) * r ^ (2 - (n : ℝ)) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < ((n : ℝ) - 2) / 2 := by linarith
  have hc : 0 ≤ 2 * (4 * Real.pi) ^ (-(n : ℝ) / 2) := by positivity
  have h := integrated_kernel_bound (secondIntegrand n r q)
    (second_integrand_integrable n hn hr hq) ha hr hc
    (fun s hs => second_integrand_bound n hs hq)
  have he : -2 * (((n : ℝ) - 2) / 2) = 2 - (n : ℝ) := by ring
  rw [he] at h
  exact h

end Mazya60.Bessel

#print axioms Mazya60.Bessel.inverse_gaussian_integral
#print axioms Mazya60.Bessel.scaled_gamma_integrable
#print axioms Mazya60.Bessel.inverse_gaussian_integrable
#print axioms Mazya60.Bessel.majorant_integral
#print axioms Mazya60.Bessel.integrated_kernel_bound
#print axioms Mazya60.Bessel.dimension_bound

#print axioms Mazya60.Bessel.second_integrand_bound
#print axioms Mazya60.Bessel.second_integrand_integrable
#print axioms Mazya60.Bessel.scalar_kernel_size
