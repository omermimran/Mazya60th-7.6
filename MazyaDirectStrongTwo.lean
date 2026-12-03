import MazyaDirectSquareMoments

/-! The final distribution interpolation in Section 3.5. -/
open Set MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace Mazya60.Direct

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

private theorem moment_tail (μ : Measure X) [IsFiniteMeasure μ]
    (u : X → ℝ) (hu : Measurable u) {p t : ℝ} (hp : 0 ≤ p) (ht : 0 < t)
    (hi : Integrable (fun x => |u x| ^ p) μ) :
    μ.real {x | t < |u x|} ≤ (∫ x, |u x| ^ p ∂μ) / t^p := by
  let S := {x | t < |u x|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hu.abs
  apply (le_div_iff₀ (Real.rpow_pos_of_pos ht p)).mpr
  rw [mul_comm]
  exact (setIntegral_ge_of_const_le_real hS (measure_ne_top μ _)
    (fun x hx => Real.rpow_le_rpow ht.le (le_of_lt hx) hp) hi.integrableOn).trans
    (setIntegral_le_integral hi (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _))

private theorem high_square_moment (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |f x| ≤ M) :
    let H (t : ℝ) := t ^ (-1/2 : ℝ) * ∫ x in {x | t < 2*|f x|}, |f x| ^ (3/2 : ℝ) ∂μ
    IntegrableOn H (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), H t) = (2 * Real.sqrt 2) * ∫ x, |f x|^2 ∂μ := by
  have he (x : X) : |f x| ^ (3/2 : ℝ) *
      (∫ s in Ioo (0 : ℝ) (2*|f x|), s ^ (-1/2 : ℝ)) =
        (2 * Real.sqrt 2) * |f x|^2 := by
    rw [direct_head_negative_half_open (by positivity)]
    by_cases hz : |f x| = 0
    · simp [hz, Real.zero_rpow (by norm_num : (3/2 : ℝ) ≠ 0)]
    have hp := lt_of_le_of_ne (abs_nonneg (f x)) (Ne.symm hz)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le]
    calc
      _ = (2 * (2:ℝ) ^ (1/2 : ℝ)) * (|f x| ^ (3/2 : ℝ) * |f x| ^ (1/2 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hp, Real.sqrt_eq_rpow]; norm_num
  have hi : Integrable (fun x => |f x| ^ (3/2 : ℝ) *
      (∫ s in Ioo (0 : ℝ) (2*|f x|), s ^ (-1/2 : ℝ))) μ := by
    simp_rw [he]
    exact (direct_square_integrable μ f hf hM hb).const_mul _
  obtain ⟨ha, h⟩ := direct_weighted_tail_tonelli μ (fun x => 2*|f x|)
    (fun x => |f x| ^ (3/2 : ℝ)) (hf.abs.const_mul 2)
    (by fun_prop) (fun _ => by positivity) (fun _ => by positivity)
    (by norm_num) hi
  simp_rw [he, integral_const_mul] at h
  exact ⟨ha, h⟩

/-- Strong square-moment bound from the two neighboring strong moment bounds. -/
theorem direct_strong_two
    (μ : Measure X) [IsFiniteMeasure μ] (K : X → X → ℝ)
    (hK : Measurable (Function.uncurry K)) (hrow : ∀ x, Integrable (K x) μ)
    {B A D : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hbound : ∀ x, (∫ y, |K x y| ∂μ) ≤ B)
    (hhalf : ∀ g, Measurable g → (∃ M : ℝ, 0 ≤ M ∧ ∀ x, |g x| ≤ M) →
      (∫ x, |directApply μ K g x| ^ (3/2 : ℝ) ∂μ) ≤ A * ∫ x, |g x| ^ (3/2 : ℝ) ∂μ)
    (hthree : ∀ g, Measurable g → (∃ M : ℝ, 0 ≤ M ∧ ∀ x, |g x| ≤ M) →
      (∫ x, |directApply μ K g x|^3 ∂μ) ≤ D * ∫ x, |g x|^3 ∂μ)
    (f : X → ℝ) (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |f x| ≤ M) :
    (∫ x, |directApply μ K f x|^2 ∂μ) ≤
      (8 * (D + A * (2 * Real.sqrt 2))) * ∫ x, |f x|^2 ∂μ := by
  let u := directApply μ K f
  let L (t : ℝ) := t ^ (-2 : ℝ) * ∫ x in {x | |f x| < t}, |f x|^3 ∂μ
  let H (t : ℝ) := t ^ (-1/2 : ℝ) * ∫ x in {x | t < 2*|f x|}, |f x| ^ (3/2 : ℝ) ∂μ
  have hu := directApply_measurable μ K hK f hf
  have hbU := directApply_pointwise_bound μ K hK hrow hB hbound f hf hM hb
  obtain ⟨hLi, hL⟩ := direct_low_cube_moment μ f hf hM hb
  obtain ⟨hHi, hH⟩ := high_square_moment μ f hf hM hb
  obtain ⟨hui, hue⟩ := direct_scaled_square_moment μ u hu (mul_nonneg hM hB) hbU
  have step (t : ℝ) (ht : 0 < t) :
      t * μ.real {x | 2*t < |u x|} ≤ D * L t + A * H t := by
    let S := {x | |f x| < t}
    let l := S.indicator f
    let g := Sᶜ.indicator f
    have hS : MeasurableSet S := measurableSet_lt hf.abs measurable_const
    have hl := hf.indicator hS
    have hg := hf.indicator hS.compl
    have lbs (x : X) : |l x| ≤ M := by by_cases hx : x ∈ S <;> simp [l, hx, hb x, hM]
    have gbs (x : X) : |g x| ≤ M := by by_cases hx : x ∈ S <;> simp [g, hx, hb x, hM]
    have he : u = fun x => directApply μ K l x + directApply μ K g x := by
      have hf' : (fun x => l x + g x) = f := by
        funext x
        by_cases hx : x ∈ S <;> simp [l, g, hx]
      funext x
      rw [← directApply_add μ K hK hrow l g hl hg lbs gbs, hf']
    have hbl := directApply_pointwise_bound μ K hK hrow hB hbound l hl hM lbs
    have hbg := directApply_pointwise_bound μ K hK hrow hB hbound g hg hM gbs
    have hli : Integrable (fun x => |directApply μ K l x| ^ (3:ℝ)) μ := by
      simp only [Real.rpow_ofNat]
      exact (integrable_const ((M*B)^3)).mono'
        (((directApply_measurable μ K hK l hl).abs.pow_const 3).aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbl x) 3)
    have hgi := direct_three_halves_integrable μ (fun x => |directApply μ K g x|)
      (directApply_measurable μ K hK g hg).abs (fun _ => abs_nonneg _) (mul_nonneg hM hB) hbg
    have hleft := moment_tail μ _ (directApply_measurable μ K hK l hl) (by norm_num) ht hli
    have hright := moment_tail μ _ (directApply_measurable μ K hK g hg) (by norm_num) ht hgi
    norm_num [Real.rpow_ofNat] at hleft
    have hle : (∫ x, |l x|^3 ∂μ) = ∫ x in S, |f x|^3 ∂μ := by
      rw [← integral_indicator hS]
      congr with x
      by_cases hx : x ∈ S <;> simp [l, hx]
    have hge : (∫ x, |g x| ^ (3/2 : ℝ) ∂μ) ≤
        ∫ x in {x | t < 2*|f x|}, |f x| ^ (3/2 : ℝ) ∂μ := by
      have he' : (∫ x, |g x| ^ (3/2 : ℝ) ∂μ) = ∫ x in Sᶜ, |f x| ^ (3/2 : ℝ) ∂μ := by
        rw [← integral_indicator hS.compl]
        congr with x
        by_cases hx : x ∈ S <;> simp [g, hx, Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]
      rw [he']
      refine setIntegral_mono_set
        (direct_three_halves_integrable μ (fun x => |f x|) hf.abs (fun _ => abs_nonneg _) hM hb).integrableOn
        (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _) (Eventually.of_forall ?_)
      intro x hx
      have hx' : t ≤ |f x| := le_of_not_gt hx
      change t < 2*|f x|
      linarith
    have hlt := (div_le_div_of_nonneg_right (hthree l hl ⟨M,hM,lbs⟩) (by positivity : 0 ≤ t^3))
    have hgt := (div_le_div_of_nonneg_right ((hhalf g hg ⟨M,hM,gbs⟩).trans
      (mul_le_mul_of_nonneg_left hge hA)) (Real.rpow_nonneg ht.le (3/2 : ℝ)))
    rw [hle] at hlt
    have hh := (direct_tail_add μ (directApply μ K l) (directApply μ K g) t).trans
      (add_le_add (hleft.trans hlt) (hright.trans hgt))
    have heval (x : X) := congrFun he x
    simp_rw [← heval] at hh
    refine (mul_le_mul_of_nonneg_left hh ht.le).trans_eq ?_
    dsimp [L,H,S]
    rw [show (-2 : ℝ) = -(3:ℝ) + 1 by norm_num,
      show (-1/2 : ℝ) = -(3/2:ℝ) + 1 by norm_num,
      Real.rpow_add ht, Real.rpow_add ht, Real.rpow_neg ht.le, Real.rpow_neg ht.le,
      Real.rpow_one, Real.rpow_ofNat]
    simp only [div_eq_mul_inv]
    ring
  have hh := setIntegral_mono_on hui ((hLi.const_mul D).add (hHi.const_mul A))
    measurableSet_Ioi (fun t ht => step t ht)
  change _ ≤ ∫ t in Ioi (0 : ℝ), D * L t + A * H t at hh
  rw [integral_add (hLi.const_mul D) (hHi.const_mul A), integral_const_mul,
    integral_const_mul, hL, hH, hue] at hh
  linarith

end Mazya60.Direct
#print axioms Mazya60.Direct.direct_strong_two
