import MazyaDirectStrongTwo
import MazyaDirectTarget

/-! Section 3 assembled with a constant depending only on the growth exponent. -/
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology

noncomputable section
namespace Mazya60.Direct

theorem restrictedTesting : DirectTarget.RestrictedTestingGoal := by
  intro N d hd₀ hd
  let A := directWeakOneConstant d 1 1 1
  have hA : 0 ≤ A := by
    dsimp [A, directWeakOneConstant, atomicWeakConstant, directCotlarConstant₀, directCotlarConstant₁]
    positivity
  let P := 4 * directThreeHalvesConstant A 1
  have hP : 0 ≤ P := mul_nonneg (by norm_num) (directThreeHalvesConstant_nonneg hA)
  let Q := 8 * (P^2 + P * (2 * Real.sqrt 2))
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let C₀ := Real.sqrt (Q+1)
  have hC₀ : 0 < C₀ := Real.sqrt_pos.2 (by linarith)
  refine ⟨C₀, hC₀, ?_⟩
  intro w μ K G C J B hw hG hC hJ hB hb hsupp hμ hfin hK hsym hzero hgrowth hsize hreg
    hpos hdiag f hf hfb
  let _ : IsFiniteMeasure μ := ⟨hfin⟩
  obtain ⟨M, hM⟩ := hfb
  have hM₀ : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  have hμB : μ ≤ ENNReal.ofReal B • volume := by
    rw [hμ, ← withDensity_const]
    exact withDensity_mono (Eventually.of_forall hb)
  have hμS : μ (tsupport w)ᶜ = 0 := by
    rw [hμ, withDensity_apply _ (isClosed_tsupport _).measurableSet.compl]
    rw [lintegral_eq_zero_iff hw]
    exact (by
      filter_upwards [ae_restrict_mem (isClosed_tsupport w).measurableSet.compl] with x hx
      exact image_eq_zero_of_notMem_tsupport hx)
  let a := ∫ x, |f x|^2 ∂μ
  have ha : 0 ≤ a := integral_nonneg (fun x => sq_nonneg _)
  let H := J+G*C
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have test (h : ℝ) (hh : H < h) :
      (∫ x, |directApply μ K f x|^2 ∂μ) ≤ (C₀*h)^2*a := by
    have hh₀ : 0 < h := hH.trans_lt hh
    let k (x y : DirectTarget.E N) := h⁻¹ * K x y
    let c := C/h
    have hc : 0 ≤ c := div_nonneg hC hh₀.le
    have hcG : c*G ≤ 1 := by
      dsimp [c]
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hh₀).2 (by dsimp [H] at hh; nlinarith)
    have hk : Measurable (Function.uncurry k) := hK.const_mul _
    have hks (x y) : k x y = k y x := by simp [k, hsym x y]
    have hkz (x) : k x x = 0 := by simp [k, hzero]
    have hsz (x y) (hy : y ≠ x) : |k x y| ≤ c/(dist y x)^d := by
      rw [show |k x y| = h⁻¹ * |K x y| by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hh₀.le)]]
      have ht := mul_le_mul_of_nonneg_left (hsize x y hy.symm) (inv_nonneg.mpr hh₀.le)
      rw [dist_comm x y] at ht
      convert ht using 1
      simp [c, div_eq_mul_inv]
      ring
    have hkr (x z y) (hy : y ≠ x) (hx : dist x z ≤ dist x y/2) :
        |k x y-k z y| ≤ c*dist x z/(dist x y)^(d+1) := by
      rw [show k x y-k z y = h⁻¹*(K x y-K z y) by simp [k, mul_sub],
        abs_mul, abs_of_nonneg (inv_nonneg.mpr hh₀.le)]
      convert mul_le_mul_of_nonneg_left (hreg x z y hy.symm hx) (inv_nonneg.mpr hh₀.le) using 1
      simp [c, div_eq_mul_inv]
      ring
    have hkp (g : DirectTarget.E N → ℝ) (hg : Measurable g) (hm : ∃ b, ∀ x, |g x| ≤ b) :
        0 ≤ ∫ x, g x * (∫ y, k x y * g y ∂μ) ∂μ := by
      simp_rw [k, mul_assoc, integral_const_mul, mul_left_comm (g _), integral_const_mul]
      exact mul_nonneg (inv_nonneg.mpr hh₀.le) (hpos g hg hm)
    have hkd (S : Set (DirectTarget.E N)) (hS : MeasurableSet S) :
        (∫ x in S, indicatorIntegral μ k S x ∂μ) ≤ 1 * μ.real S := by
      unfold indicatorIntegral
      simp_rw [k, integral_const_mul]
      have ht := mul_le_mul_of_nonneg_left (hdiag S hS) (inv_nonneg.mpr hh₀.le)
      have hj : h⁻¹*J ≤ 1 := by
        rw [← div_eq_inv_mul]
        exact (div_le_iff₀ hh₀).2 (by dsimp [H] at hh; nlinarith [mul_nonneg hG hC])
      exact ht.trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hj ENNReal.toReal_nonneg)
    have hsz' (x y) : |k x y| ≤ c/(dist y x)^d := by
      by_cases hy : y = x
      · subst y; rw [hkz, abs_zero]; positivity
      · exact hsz x y hy
    obtain ⟨B₀, hB₀, rows⟩ := bounded_density_kernel_rows hd μ B c hB hc hμB k hk hsz'
    have row (x) := (rows x).1
    have bound (x) := (rows x).2
    have pair := indicator_pair_of_positive μ k hk hks row hB₀ zero_le_one bound hkp hkd
    have hweakC : directWeakOneConstant d c G 1 ≤ A := by
      let F (v : ℝ) := 2 * ((3 + 2*v*(2:ℝ)^d) *
        (2*(v*(4*(5:ℝ)^d) + 2*v*(2:ℝ)^d + Real.sqrt (2*(5:ℝ)^d) +
          32*(5:ℝ)^d + v*(3:ℝ)^d) + 2))
      have he : directWeakOneConstant d c G 1 = F (c*G) := by
        dsimp [F, directWeakOneConstant, atomicWeakConstant,
          directCotlarConstant₀, directCotlarConstant₁]
        ring
      have he' : A = F 1 := by
        dsimp [A, F, directWeakOneConstant, atomicWeakConstant,
          directCotlarConstant₀, directCotlarConstant₁]
        ring
      rw [he, he']
      have hv : 0 ≤ c*G := mul_nonneg hc hG
      dsimp [F]
      gcongr
    have hweak (g : DirectTarget.E N → ℝ) (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x)
        (hgb : ∃ m : ℝ, 0 ≤ m ∧ ∀ x, |g x| ≤ m) (t : ℝ) (ht : 0 < t) :
        μ.real {x | t < |directApply μ k g x|} ≤ A * (∫ x, g x ∂μ) / t := by
      obtain ⟨m, hm, hgm⟩ := hgb
      refine (weak_one_bounded_density_nonnegative hd₀ hd μ k hk hG hc zero_le_one hB hμB
        hks hkz hgrowth hsz hkr hkp hkd _ hsupp hμS g hg hg₀ hm
        hgm ht).trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hweakC (integral_nonneg hg₀)) ht.le
    have hl (g : DirectTarget.E N → ℝ) (hg : Measurable g) (m : ℝ) (hm : 0 ≤ m)
        (hg₀ : ∀ x, 0 ≤ g x) (hgm : ∀ x, g x ≤ m) (t : ℝ) (ht : 0 < t) :=
      direct_lorentz_weak_two μ k hk hks row hB₀ zero_le_one bound pair g hg hm hg₀ hgm ht
    have hhalf (g : DirectTarget.E N → ℝ) (hg : Measurable g)
        (hgb : ∃ m : ℝ, 0 ≤ m ∧ ∀ x, |g x| ≤ m) :
        (∫ x, |directApply μ k g x|^(3/2 : ℝ) ∂μ) ≤ P * ∫ x, |g x|^(3/2 : ℝ) ∂μ := by
      obtain ⟨m, hm, hb⟩ := hgb
      exact direct_strong_three_halves_signed μ k hk row hB₀
        (directThreeHalvesConstant_nonneg hA) bound
        (fun g hg hg₀ ⟨m, hm, hgm⟩ => direct_strong_three_halves_nonnegative μ k hk row
          hB₀ hA zero_le_one bound hweak hl g hg hg₀ hm hgm) g hg hm hb
    have hthree (g : DirectTarget.E N → ℝ) (hg : Measurable g)
        (hgb : ∃ m : ℝ, 0 ≤ m ∧ ∀ x, |g x| ≤ m) :
        (∫ x, |directApply μ k g x|^3 ∂μ) ≤ P^2 * ∫ x, |g x|^3 ∂μ := by
      obtain ⟨m, hm, hb⟩ := hgb
      exact direct_strong_three μ k hk hks row hB₀ hP bound hhalf g hg hm hb
    have ht := direct_strong_two μ k hk row hB₀ hP (sq_nonneg P) bound hhalf hthree f hf hM₀ hM
    have hscale (x) : directApply μ K f x = h * directApply μ k f x := by
      unfold directApply
      simp_rw [k, mul_assoc, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hh₀.ne', one_mul]
    simp_rw [hscale, abs_mul, abs_of_pos hh₀, mul_pow, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left ht (sq_nonneg h)).trans ?_
    change h^2 * (Q*a) ≤ C₀^2*h^2*a
    have hc₂ : C₀^2 = Q+1 := Real.sq_sqrt (by linarith)
    rw [hc₂]
    nlinarith only [mul_nonneg (sq_nonneg h) ha]
  have hlim : Tendsto (fun h : ℝ => (C₀*h)^2*a) (𝓝[Set.Ioi H] H) (𝓝 ((C₀*H)^2*a)) :=
    ((continuous_const.mul continuous_id).pow 2 |>.mul continuous_const).continuousWithinAt
  have hlev : ∀ᶠ h in 𝓝[Set.Ioi H] H, (∫ x, |directApply μ K f x|^2 ∂μ) ≤ (C₀*h)^2*a := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact test h hh
  have ht := ge_of_tendsto hlim hlev
  simpa only [directApply, a, H, sq_abs] using ht

end Mazya60.Direct
#print axioms Mazya60.Direct.restrictedTesting
