import MazyaBessel

/-!
# Mazya 60: off-diagonal regularity of the scalar Bessel kernel

No differentiation under an improper integral is needed. Estimate the
finite difference of the explicit heat integrand and then integrate two
inverse-Gaussian majorants. The Fourier realization is not proved here.
-/
open Set MeasureTheory
noncomputable section
namespace Mazya60.Bessel

/-- Exponential difference on a half-line, obtained from 1+x ≤ exp x. -/
theorem exp_difference_ordered {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    abs (Real.exp a - Real.exp b) ≤ (b - a) * Real.exp c := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a - b))
    (Real.exp_nonneg b)
  rw [← Real.exp_add, show a - b + b = a by ring] at he
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab))]
  calc
    -(Real.exp a - Real.exp b) ≤ (b - a) * Real.exp b := by nlinarith only [he]
    _ ≤ (b - a) * Real.exp c :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbc) (sub_nonneg.mpr hab)

theorem exp_difference_bound {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) :
    abs (Real.exp a - Real.exp b) ≤ abs (a - b) * Real.exp c := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    convert exp_difference_ordered h hb using 1 <;> ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm (Real.exp a) (Real.exp b)]
    exact exp_difference_ordered h ha

/-- Difference of squares, with the two factors separately controlled. -/
theorem square_difference_bound {x y R h : ℝ}
    (hx : abs x ≤ R) (hy : abs y ≤ R) (hxy : abs (x-y) ≤ h) :
    abs (x^2-y^2) ≤ 2 * R * h := by
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have hsum : abs (x+y) ≤ 2*R := by
    calc
      _ ≤ abs x + abs y := abs_add_le x y
      _ ≤ _ := by linarith
  rw [show x^2-y^2 = (x+y)*(x-y) by ring, abs_mul]
  exact mul_le_mul hsum hxy (abs_nonneg _) (by linarith)

/-- A product-difference estimate without any sign assumption on the
    polynomial factors. -/
theorem product_difference_bound {p P e E A B D F : ℝ}
    (hp : abs p ≤ A) (he : abs E ≤ B)
    (hd : abs (p-P) ≤ D) (hf : abs (e-E) ≤ F) :
    abs (p*e-P*E) ≤ A*F+D*B := by
  have hA : 0 ≤ A := (abs_nonneg p).trans hp
  have hD : 0 ≤ D := (abs_nonneg (p-P)).trans hd
  rw [show p*e-P*E = p*(e-E)+(p-P)*E by ring]
  calc
    _ ≤ abs (p*(e-E)) + abs ((p-P)*E) := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hp hf (abs_nonneg _) hA)
        (mul_le_mul hd he (abs_nonneg _) hD)

/-- A finite-difference estimate for the explicit heat integrand.
    L is a common lower radius; both radii are at most 3 L. -/
theorem second_integrand_difference (n : ℕ) {L r R q Q h s : ℝ}
    (hL : 0 < L) (hs : 0 < s) (hh : 0 ≤ h)
    (hr : L ≤ r) (hR : L ≤ R) (hr' : r ≤ 3*L) (hR' : R ≤ 3*L)
    (hq : abs q ≤ 3*L) (hQ : abs Q ≤ 3*L)
    (hrr : abs (r-R) ≤ h) (hqq : abs (q-Q) ≤ h) :
    abs (secondIntegrand n r q s - secondIntegrand n R Q s) ≤
      (4 * (4*Real.pi)^ (-(n:ℝ)/2) * h) *
        (L * majorant ((n:ℝ)/2) L s +
          L^3 * majorant ((n:ℝ)/2+1) L s) := by
  let c : ℝ := (4*Real.pi)^ (-(n:ℝ)/2)
  let w : ℝ := s ^ (-(n:ℝ)/2)
  let z : ℝ := Real.exp (-(L^2/8/s))
  let p : ℝ := 1/2-q^2/(4*s)
  let P : ℝ := 1/2-Q^2/(4*s)
  let e : ℝ := Real.exp (-s-r^2/(4*s))
  let E : ℝ := Real.exp (-s-R^2/(4*s))
  let d : ℝ := 6*L*h/(4*s)
  let b : ℝ := 1/2+9*L^2/(4*s)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hden : 0 < 4*s := by positivity
  have hq2 : q^2 ≤ 9*L^2 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hq
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ 3*L+q by linarith)]
  have hp : abs p ≤ b := by
    have hqdiv : q^2/(4*s) ≤ 9*L^2/(4*s) :=
      div_le_div_of_nonneg_right hq2 hden.le
    have hq0 : 0 ≤ q^2/(4*s) := by positivity
    dsimp [p,b]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hqdiff := square_difference_bound hq hQ hqq
  have hpd : abs (p-P) ≤ d := by
    dsimp [p,P,d]
    rw [show (1/2-q^2/(4*s))-(1/2-Q^2/(4*s)) =
        (Q^2-q^2)/(4*s) by ring, abs_div, abs_of_pos hden,
      abs_sub_comm (Q^2) (q^2)]
    apply div_le_div_of_nonneg_right _ hden.le
    linarith
  have hr2 : L^2 ≤ r^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r+L by linarith)]
  have hR2 : L^2 ≤ R^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ R+L by linarith)]
  have hexp_arg (t : ℝ) (ht : L^2 ≤ t^2) :
      -s-t^2/(4*s) ≤ -(L^2/8/s) := by
    have h₁ := div_le_div_of_nonneg_right ht hden.le
    have h₂ : 0 ≤ L^2/(4*s) := by positivity
    have h₃ : L^2/8/s = (L^2/(4*s))/2 := by ring
    rw [h₃]
    linarith
  have hE : abs E ≤ z := by
    dsimp [E,z]
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (hexp_arg R hR2)
  have hrr' : abs r ≤ 3*L := by rw [abs_of_nonneg (by linarith : 0 ≤ r)]; exact hr'
  have hRR' : abs R ≤ 3*L := by rw [abs_of_nonneg (by linarith : 0 ≤ R)]; exact hR'
  have hrdiff := square_difference_bound hrr' hRR' hrr
  have hed : abs (e-E) ≤ d*z := by
    dsimp [e,E,z,d]
    apply (exp_difference_bound (hexp_arg r hr2) (hexp_arg R hR2)).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    rw [show (-s-r^2/(4*s))-(-s-R^2/(4*s)) = (R^2-r^2)/(4*s) by ring,
      abs_div, abs_of_pos hden, abs_sub_comm (R^2) (r^2)]
    apply div_le_div_of_nonneg_right _ hden.le
    linarith
  have hprod := product_difference_bound hp hE hpd hed
  have hform : abs (secondIntegrand n r q s-secondIntegrand n R Q s) =
      c*w*abs (p*e-P*E) := by
    unfold secondIntegrand
    change abs (c*w*p*e-c*w*P*E) = _
    rw [show c*w*p*e-c*w*P*E = (c*w)*(p*e-P*E) by ring,
      abs_mul, abs_of_nonneg (mul_nonneg hc hw)]
  have hpoly : b*d+d ≤ 4*h*(L/s+L^3/s^2) := by
    dsimp [b,d]
    have heq : (1/2+9*L^2/(4*s))*(6*L*h/(4*s)) + 6*L*h/(4*s) =
        (9/4)*(L*h/s)+(27/8)*(L^3*h/s^2) := by
      field_simp [ne_of_gt hs] <;> ring
    rw [heq]
    have h₁ : 0 ≤ L*h/s := by positivity
    have h₂ : 0 ≤ L^3*h/s^2 := by positivity
    have heq' : 4*h*(L/s+L^3/s^2) = 4*(L*h/s)+4*(L^3*h/s^2) := by ring
    rw [heq']
    linarith
  have hs1 : s^(-((n:ℝ)/2+1)) = w/s := by
    dsimp [w]
    rw [show -((n:ℝ)/2+1) = -(n:ℝ)/2-1 by ring, Real.rpow_sub hs, Real.rpow_one]
  have hs2 : s^(-((n:ℝ)/2+1+1)) = w/s^2 := by
    dsimp [w]
    rw [show -((n:ℝ)/2+1+1) = -(n:ℝ)/2-2 by ring, Real.rpow_sub hs, Real.rpow_ofNat]
  calc
    _ = c*w*abs (p*e-P*E) := hform
    _ ≤ c*w*(b*(d*z)+d*z) := mul_le_mul_of_nonneg_left hprod (mul_nonneg hc hw)
    _ = c*w*((b*d+d)*z) := by ring
    _ ≤ c*w*((4*h*(L/s+L^3/s^2))*z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly hz) (mul_nonneg hc hw)
    _ = _ := by
      unfold majorant
      rw [hs1, hs2]
      change c*w*(4*h*(L/s+L^3/s^2)*z) = 4*c*h*(L*(w/s*z)+L^3*(w/s^2*z))
      ring

/-- The scalar regularity constant, using the two Gaussian moments. -/
def differenceConstant (n : ℕ) : ℝ :=
  4 * (4*Real.pi)^ (-(n:ℝ)/2) *
    ((8:ℝ)^((n:ℝ)/2)*Real.Gamma ((n:ℝ)/2) +
      (8:ℝ)^((n:ℝ)/2+1)*Real.Gamma ((n:ℝ)/2+1))

/-- Integrate the explicit finite difference. Both heat integrands are
    genuinely integrable by the preceding Bessel module. -/
theorem scalar_kernel_difference (n : ℕ) (hn : 2 < n)
    {L r R q Q h : ℝ}
    (hL : 0 < L) (hh : 0 ≤ h)
    (hr : L ≤ r) (hR : L ≤ R) (hr' : r ≤ 3*L) (hR' : R ≤ 3*L)
    (hq : abs q ≤ 3*L) (hQ : abs Q ≤ 3*L)
    (hq2 : q^2 ≤ r^2) (hQ2 : Q^2 ≤ R^2)
    (hrr : abs (r-R) ≤ h) (hqq : abs (q-Q) ≤ h) :
    abs (scalarKernel n r q - scalarKernel n R Q) ≤
      differenceConstant n * h * L^(1-(n:ℝ)) := by
  let a : ℝ := (n:ℝ)/2
  let c : ℝ := 4*(4*Real.pi)^ (-(n:ℝ)/2)*h
  let F : ℝ → ℝ := fun s => secondIntegrand n r q s - secondIntegrand n R Q s
  have hn' : (2:ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp [a]; linarith
  have ha' : 0 < a+1 := by linarith
  have h1 : IntegrableOn (secondIntegrand n r q) (Ioi 0) volume :=
    second_integrand_integrable n hn (hL.trans_le hr) hq2
  have h2 : IntegrableOn (secondIntegrand n R Q) (Ioi 0) volume :=
    second_integrand_integrable n hn (hL.trans_le hR) hQ2
  have hF : IntegrableOn F (Ioi 0) volume := h1.sub h2
  have hm1 : IntegrableOn (majorant a L) (Ioi 0) volume :=
    inverse_gaussian_integrable ha (by positivity : 0 < L^2/8)
  have hm2 : IntegrableOn (majorant (a+1) L) (Ioi 0) volume :=
    inverse_gaussian_integrable ha' (by positivity : 0 < L^2/8)
  have hm : IntegrableOn
      (fun s => c*(L*majorant a L s + L^3*majorant (a+1) L s))
      (Ioi 0) volume :=
    ((hm1.const_mul L).add (hm2.const_mul (L^3))).const_mul c
  have hi1 : L * L^(-2*a) = L^(1-(n:ℝ)) := by
    calc
      _ = L^(1:ℝ)*L^(-2*a) := by rw [Real.rpow_one]
      _ = L^(1+(-2*a)) := (Real.rpow_add hL _ _).symm
      _ = _ := by congr 1; dsimp [a]; ring
  have hi2 : L^3 * L^(-2*(a+1)) = L^(1-(n:ℝ)) := by
    calc
      _ = L^(3:ℝ)*L^(-2*(a+1)) := by rw [Real.rpow_ofNat]
      _ = L^(3+(-2*(a+1))) := (Real.rpow_add hL _ _).symm
      _ = _ := by congr 1; dsimp [a]; ring
  have hval : (∫ s : ℝ in Ioi 0, c*(L*majorant a L s +
      L^3*majorant (a+1) L s)) = differenceConstant n * h * L^(1-(n:ℝ)) := by
    rw [integral_const_mul, integral_add (hm1.const_mul L) (hm2.const_mul (L^3)),
      integral_const_mul, integral_const_mul, majorant_integral ha hL,
      majorant_integral ha' hL]
    rw [show L * ((8:ℝ)^a * Real.Gamma a * L^(-2*a)) =
        ((8:ℝ)^a * Real.Gamma a) * (L*L^(-2*a)) by ring,
      show L^3 * ((8:ℝ)^(a+1) * Real.Gamma (a+1) * L^(-2*(a+1))) =
        ((8:ℝ)^(a+1) * Real.Gamma (a+1)) * (L^3*L^(-2*(a+1))) by ring,
      hi1, hi2]
    unfold differenceConstant
    dsimp [c,a]
    ring
  calc
    _ = abs (∫ s : ℝ in Ioi 0, F s) := by
      unfold scalarKernel
      dsimp [F]
      rw [integral_sub h1 h2]
    _ ≤ ∫ s : ℝ in Ioi 0, abs (F s) := abs_integral_le_integral_abs
    _ ≤ ∫ s : ℝ in Ioi 0, c*(L*majorant a L s + L^3*majorant (a+1) L s) := by
      apply setIntegral_mono_on hF.abs hm measurableSet_Ioi
      intro s hs
      exact second_integrand_difference n hL hs hh hr hR hr' hR' hq hQ hrr hqq
    _ = _ := hval

/-- The usual local off-diagonal formulation, with lower radius r/2.
    In Euclidean space r and R are the two norms, q and Q the corresponding
    distinguished coordinates, and h is the distance between the points. -/
theorem scalar_kernel_local_difference (n : ℕ) (hn : 2 < n)
    {r R q Q h : ℝ} (hr : 0 < r) (hh : 0 ≤ h) (hsmall : h ≤ r/2)
    (hq : abs q ≤ r) (hQ : abs Q ≤ R)
    (hrr : abs (r-R) ≤ h) (hqq : abs (q-Q) ≤ h) :
    abs (scalarKernel n r q - scalarKernel n R Q) ≤
      differenceConstant n * h * (r/2)^(1-(n:ℝ)) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hrr
  have hRlo : r/2 ≤ R := by linarith
  have hRhi : R ≤ 3*(r/2) := by linarith
  have hq2 : q^2 ≤ r^2 := by
    have hm := mul_nonneg (sub_nonneg.mpr hq)
      (add_nonneg hr.le (abs_nonneg q))
    nlinarith only [hm, sq_abs q]
  have hQ2 : Q^2 ≤ R^2 := by
    have hR0 : 0 ≤ R := (abs_nonneg Q).trans hQ
    have hm := mul_nonneg (sub_nonneg.mpr hQ)
      (add_nonneg hR0 (abs_nonneg Q))
    nlinarith only [hm, sq_abs Q]
  exact scalar_kernel_difference n hn (by linarith : 0 < r/2) hh
    (by linarith) hRlo (by linarith) hRhi
    (hq.trans (by linarith)) (hQ.trans hRhi) hq2 hQ2 hrr hqq

end Mazya60.Bessel

#print axioms Mazya60.Bessel.exp_difference_bound
#print axioms Mazya60.Bessel.square_difference_bound
#print axioms Mazya60.Bessel.product_difference_bound
#print axioms Mazya60.Bessel.second_integrand_difference

#print axioms Mazya60.Bessel.scalar_kernel_difference

#print axioms Mazya60.Bessel.scalar_kernel_local_difference
