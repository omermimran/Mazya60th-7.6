import MazyaDirectCutoffs
import MazyaDirectLocalTruncation

/-! Localization by averaging compact cutoffs over their centers. -/
open Set MeasureTheory Metric
open scoped ENNReal ContDiff Topology BigOperators

noncomputable section
namespace Mazya60.DirectTarget

/-- Tonelli and translation invariance count each point with the same weight
when the center of a closed ball is integrated over Lebesgue measure. -/
theorem average_closedBall_lintegral {n : ℕ} (r : ℝ)
    (F : E n → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z : E n, ∫⁻ x in closedBall z r, F x) =
      volume (closedBall (0 : E n) r) * ∫⁻ x, F x := by
  let G (z x : E n) := (closedBall z r).indicator F x
  let S : Set (E n × E n) := {p | dist p.2 p.1 ≤ r}
  have hs : MeasurableSet S := measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
  have hG : Measurable (Function.uncurry G) := by
    change Measurable (S.indicator (fun p : E n × E n => F p.2))
    exact (hF.comp measurable_snd).indicator hs
  have hg (z x : E n) : G z x = (closedBall x r).indicator (fun _ => F x) z := by
    by_cases h : x ∈ closedBall z r
    · have h' : z ∈ closedBall x r := by simpa [mem_closedBall, dist_comm] using h
      simp [G, h, h']
    · have h' : z ∉ closedBall x r := by simpa [mem_closedBall, dist_comm] using h
      simp [G, h, h']
  calc
    _ = ∫⁻ z : E n, ∫⁻ x : E n, G z x := by
      simp only [G, lintegral_indicator measurableSet_closedBall]
    _ = ∫⁻ x : E n, ∫⁻ z : E n, G z x := lintegral_lintegral_swap hG.aemeasurable
    _ = ∫⁻ x : E n, volume (closedBall (0 : E n) r) * F x := by
      apply lintegral_congr
      intro x
      simp_rw [hg, lintegral_indicator measurableSet_closedBall, lintegral_const,
        Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.addHaar_closedBall_center]
      exact mul_comm _ _
    _ = _ := lintegral_const_mul _ hF

private def unitBump (n : ℕ) : ContDiffBump (0 : E n) :=
  ⟨2, 3, by norm_num, by norm_num⟩

private def unitCutoff (n : ℕ) : Test n :=
  ⟨unitBump n, (unitBump n).contDiff, (unitBump n).hasCompactSupport⟩

/-- Localize the test around a center without changing it on the unit ball. -/
def centeredTest {n : ℕ} (z : E n) (u : Test n) : Test n :=
  mulTest (translateTest (unitCutoff n) z) u

theorem D_centeredTest {n : ℕ} (i : Fin n) (z x : E n)
    (u : Test n) (hx : x ∈ closedBall z 1) :
    D i (centeredTest z u).1 x = D i u.1 x := by
  have hx' : x-z ∈ ball (0 : E n) (unitBump n).rIn := by
    change dist (x-z) 0 < 2
    rw [dist_zero_right, ← dist_eq_norm]
    exact (mem_closedBall.mp hx).trans_lt (by norm_num)
  have hχ := ((unitBump n).eventuallyEq_one_of_mem_ball hx').comp_tendsto
    ((continuous_id.sub continuous_const).continuousAt (x := x))
  have he : (centeredTest z u).1 =ᶠ[𝓝 x] u.1 := hχ.mono fun y hy => by
    change (unitBump n) (y-z) * u.1 y = u.1 y
    change (unitBump n) (y-z) = 1 at hy
    rw [hy, one_mul]
  unfold D
  rw [he.fderiv_eq]

/-- The averaged cutoff energy is uniformly bounded by the original energy. -/
theorem average_centeredTest_energy (n : ℕ) :
    ∃ B : ℝ≥0∞, B ≠ 0 ∧ B ≠ ⊤ ∧ ∀ u : Test n,
      (∫⁻ z : E n, energy (centeredTest z u)) ≤ B * energy u := by
  let χ := unitCutoff n
  let P (x : E n) := ENNReal.ofReal (energyProfile χ x)
  let d := ENNReal.ofReal (2 + (n:ℝ)/4)
  let C := 21 * (∫⁻ x, P x) * d
  have hP : Measurable P := (energyProfile_continuous χ).measurable.ennreal_ofReal
  have hfin : (∫⁻ x, P x) ≠ ⊤ := ((energyProfile_lintegral_le χ).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (energy_lt_top χ))).ne
  have hC : C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hfin) ENNReal.ofReal_ne_top
  refine ⟨1+C, by simp, ENNReal.add_ne_top.mpr ⟨by simp, hC⟩, ?_⟩
  intro u
  let F (x : E n) := ENNReal.ofReal (energyProfile u x)
  have hF : Measurable F := (energyProfile_continuous u).measurable.ennreal_ofReal
  let G (z x : E n) := 21 * P (x-z) * F x
  have hG : Measurable (Function.uncurry G) :=
    (measurable_const.mul (hP.comp (measurable_snd.sub measurable_fst))).mul
      (hF.comp measurable_snd)
  have hshift (x : E n) : (∫⁻ z : E n, P (x-z)) = ∫⁻ z, P z :=
    ((volume : Measure (E n)).measurePreserving_sub_left x).lintegral_comp hP
  calc
    _ ≤ ∫⁻ z, ∫⁻ x, G z x := by
      apply lintegral_mono
      intro z
      apply lintegral_mono
      intro x
      have h := L_mulTest_sq_le (translateTest χ z) u x
      rw [energyProfile_translateTest] at h
      change ENNReal.ofReal ((L (centeredTest z u).1 x)^2) ≤ G z x
      apply (ENNReal.ofReal_le_ofReal h).trans_eq
      rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num : 0 ≤ (21:ℝ)) (energyProfile_nonneg χ (x-z))),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (21:ℝ))]
      simp [G, P, F]
    _ = ∫⁻ x, ∫⁻ z, G z x := lintegral_lintegral_swap hG.aemeasurable
    _ = 21 * (∫⁻ x, P x) * ∫⁻ x, F x := by
      rw [← lintegral_const_mul _ hF]
      apply lintegral_congr
      intro x
      have hp : Measurable (fun z : E n => P (x-z)) :=
        hP.comp ((measurable_const (a := x)).sub measurable_id)
      have hh : (∫⁻ z : E n, 21 * P (x-z) * F x) =
          (∫⁻ z : E n, 21 * P (x-z)) * F x :=
        lintegral_mul_const _ (measurable_const.mul hp)
      dsimp only [G]
      rw [hh, lintegral_const_mul _ hp, hshift]
    _ ≤ C * energy u := by
      change _ ≤ ((21 * (∫⁻ x, P x)) * d) * energy u
      rw [mul_assoc (21 * (∫⁻ x, P x))]
      exact mul_le_mul_of_nonneg_left (energyProfile_lintegral_le u) bot_le
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left bot_le) bot_le

private theorem strong_of_capacity_zero {n : ℕ} (i : Fin n) (a : E n → ℝ)
    (ha : Measurable a) (hcap : capacityBound i a 0) : strongBound i a 0 := by
  let F (x : E n) := ENNReal.ofReal ((a x)^2)
  have hm : Measurable F := (ha.pow_const (2:ℕ)).ennreal_ofReal
  have hzero (z : E n) : (∫⁻ x in closedBall z 1, F x) = 0 :=
    le_antisymm ((hcap _ (isCompact_closedBall z 1)).trans_eq (zero_mul _)) bot_le
  have h := average_closedBall_lintegral 1 F hm
  simp only [hzero, lintegral_zero] at h
  have hball : volume (closedBall (0 : E n) 1) ≠ 0 := measure_closedBall_pos _ _ zero_lt_one |>.ne'
  have hz := (mul_eq_zero.mp h.symm).resolve_left hball
  have hae := (lintegral_eq_zero_iff hm).mp hz
  intro u
  rw [zero_mul]
  apply le_of_eq
  rw [← lintegral_zero]
  apply lintegral_congr_ae
  filter_upwards [hae] with x hx
  have hx' : a x = 0 := by
    change ENNReal.ofReal ((a x)^2) = 0 at hx
    have hh := ENNReal.ofReal_eq_zero.mp hx
    nlinarith
  simp [hx']

/-- Global strong domination in a fixed direction, with a finite uniform constant. -/
theorem strong_of_capacity {n : ℕ} (hn : 2 < n) (i : Fin n) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      ∀ (a : E n → ℝ) (A : ℝ≥0∞), Measurable a → A ≠ ⊤ →
        capacityBound i a A → strongBound i a (C*A) := by
  obtain ⟨C, hC, hlocal⟩ := local_strong_of_capacity hn i
  obtain ⟨B, hB0, hBfin, henergy⟩ := average_centeredTest_energy n
  let m := volume (closedBall (0 : E n) 1)
  have hm0 : m ≠ 0 := (measure_closedBall_pos _ _ zero_lt_one).ne'
  have hmfin : m ≠ ⊤ := (isCompact_closedBall (0 : E n) 1).measure_lt_top.ne
  let K := m⁻¹ * ENNReal.ofReal C * B
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hm0) ENNReal.ofReal_ne_top) hBfin
  refine ⟨1+K, by simp, ENNReal.add_ne_top.mpr ⟨by simp, hK⟩, ?_⟩
  intro a A ha hA hcap
  by_cases hA0 : A = 0
  · subst A
    simpa using strong_of_capacity_zero i a ha hcap
  intro u
  let W (x : E n) := ENNReal.ofReal ((a x * D i u.1 x)^2)
  have hf : Measurable (D i u.1) := (derivativeTest u i).2.1.continuous.measurable
  have hW : Measurable W := ((ha.mul hf).pow_const (2 : ℕ)).ennreal_ofReal
  have hh (z : E n) :
      (∫⁻ x in closedBall z 1, W x) ≤ (ENNReal.ofReal C * A) * energy (centeredTest z u) := by
    have he := setLIntegral_congr_fun (μ := (volume : Measure (E n)))
      measurableSet_closedBall (fun x hx => by
        change W x = ENNReal.ofReal ((a x * D i (centeredTest z u).1 x)^2)
        rw [D_centeredTest i z x u hx])
    rw [he]
    exact hlocal a A ha hA0 hA hcap z (centeredTest z u)
  have hbound : m * (∫⁻ x, W x) ≤ (ENNReal.ofReal C * A) * (B * energy u) := by
    rw [← average_closedBall_lintegral 1 W hW]
    refine (lintegral_mono hh).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA)]
    exact mul_le_mul_of_nonneg_left (henergy u) bot_le
  calc
    (∫⁻ x, W x) = m⁻¹ * (m * ∫⁻ x, W x) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hm0 hmfin, one_mul]
    _ ≤ m⁻¹ * ((ENNReal.ofReal C * A) * (B * energy u)) := mul_le_mul_of_nonneg_left hbound bot_le
    _ = (K*A) * energy u := by simp [K, mul_assoc, mul_left_comm, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left bot_le) bot_le) bot_le

/-- The manuscript's quantitative sufficiency with a constant depending only on dimension. -/
theorem quantitative : QuantitativeGoal := by
  intro n hn
  classical
  choose C hC0 hCf hC using fun i : Fin n => strong_of_capacity (by omega : 2 < n) i
  let P := 1 + ∑ i : Fin n, C i
  have hp : P ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.sum_ne_top.mpr fun i _ => hCf i⟩
  refine ⟨P, by simp [P], hp, ?_⟩
  intro i a A ha hA hcap u
  have hi : C i ≤ P := (Finset.single_le_sum (fun _ _ => bot_le)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left bot_le)
  exact (hC i a A ha hA hcap u).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi bot_le) bot_le)

end Mazya60.DirectTarget
#print axioms Mazya60.DirectTarget.average_closedBall_lintegral

#print axioms Mazya60.DirectTarget.average_centeredTest_energy

#print axioms Mazya60.DirectTarget.quantitative
