import MazyaDirectSobolevFourier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Affine rescaling of the admissible tests in the ball growth argument. -/
open Set MeasureTheory
open scoped ContDiff ENNReal BigOperators

noncomputable section
namespace Mazya60.DirectTarget

private theorem D_affine {n : ℕ} (i : Fin n) {v : E n → ℝ}
    (hv : Differentiable ℝ v) (x y : E n) (c : ℝ) :
    D i (fun z => v (c • (z - x))) y = c * D i v (c • (y - x)) := by
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
  have hsmul := hsub.const_smul c
  have h := (hv (c • (y - x))).hasFDerivAt.comp y hsmul
  change HasFDerivAt (fun z => v (c • (z - x))) _ y at h
  unfold D
  rw [h.fderiv]
  simp

/-- The test (r v((y-x)/r)) at center (x) and positive radius (r). -/
def rescaleTest {n : ℕ} (v : Test n) (x : E n) {r : ℝ} (hr : 0 < r) : Test n :=
  ⟨fun y => r * v.1 (r⁻¹ • (y-x)),
    contDiff_const.mul (v.2.1.comp ((contDiff_id.sub contDiff_const).const_smul _)),
    ((v.2.2.comp_smul (inv_ne_zero hr.ne')).comp_homeomorph
      (Homeomorph.subRight x)).mul_left⟩

theorem D_rescaleTest {n : ℕ} (v : Test n) (i : Fin n) (x y : E n)
    {r : ℝ} (hr : 0 < r) :
    D i (rescaleTest v x hr).1 y = D i v.1 (r⁻¹ • (y-x)) := by
  change D i (fun z => r * v.1 (r⁻¹ • (z-x))) y = _
  have hv := v.2.1.differentiable (by simp)
  have hmap : Differentiable ℝ (fun z : E n => r⁻¹ • (z-x)) := by
    intro z
    exact (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x).const_smul r⁻¹).differentiableAt
  have hd : Differentiable ℝ (fun z => v.1 (r⁻¹ • (z-x))) := hv.comp hmap
  have hs := (hd y).hasFDerivAt.const_smul r
  change HasFDerivAt (fun z => r * v.1 (r⁻¹ • (z-x))) _ y at hs
  unfold D at ⊢
  rw [hs.fderiv]
  change r * D i (fun z => v.1 (r⁻¹ • (z-x))) y = _
  rw [D_affine i hv, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  rfl

theorem L_rescaleTest {n : ℕ} (v : Test n) (x y : E n)
    {r : ℝ} (hr : 0 < r) :
    L (rescaleTest v x hr).1 y =
      r * v.1 (r⁻¹ • (y-x)) - r⁻¹ * ∑ j : Fin n, D j (D j v.1) (r⁻¹ • (y-x)) := by
  have h (j : Fin n) : D j (D j (rescaleTest v x hr).1) y =
      r⁻¹ * D j (D j v.1) (r⁻¹ • (y-x)) := by
    rw [show D j (rescaleTest v x hr).1 =
      fun z => D j v.1 (r⁻¹ • (z-x)) from funext fun z => D_rescaleTest v j x z hr]
    exact D_affine j ((derivativeTest v j).2.1.differentiable (by simp)) x y r⁻¹
  simp only [L, rescaleTest]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => h j

/-- The energy of a rescaled test has the growth exponent at radii at most one. -/
theorem energy_rescaleTest_le {n : ℕ} (hn : 2 ≤ n) (v : Test n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : E n) (r : ℝ) (hr : 0 < r), r ≤ 1 →
      energy (rescaleTest v x hr) ≤ ENNReal.ofReal (C * r^(n-2)) := by
  let F (y : E n) : ℝ := (|v.1 y| + |v.1 y - L v.1 y|)^2
  have hF : Integrable F := by
    have hv : MemLp (complexTest v : E n → ℂ) 2 := (complexTest v).memLp _
    have hw : MemLp ((complexTest v - complexL v : SchwartzMap (E n) ℂ) : E n → ℂ) 2 :=
      (complexTest v - complexL v).memLp _
    have hsum := hv.norm.add hw.norm
    have hh := (memLp_two_iff_integrable_sq_norm hsum.aestronglyMeasurable).mp hsum
    convert hh using 1
    ext y
    change F y = ‖‖complexTest v y‖ + ‖(complexTest v - complexL v) y‖‖^2
    rw [SchwartzMap.sub_apply, complexTest_apply, complexL_apply, ← Complex.ofReal_sub,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  refine ⟨∫ y, F y, integral_nonneg fun _ => sq_nonneg _, ?_⟩
  intro x r hr hr1
  let U := rescaleTest v x hr
  have hU : MemLp (complexL U : E n → ℂ) 2 := (complexL U).memLp _
  have hu : Integrable (fun y => (L U.1 y)^2) := by
    simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU
  rw [show energy U = ENNReal.ofReal (∫ y, (L U.1 y)^2) from
    (ofReal_integral_eq_lintegral_ofReal hu
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm]
  apply ENNReal.ofReal_le_ofReal
  have hscale := (hF.comp_smul (inv_ne_zero hr.ne')).comp_sub_right x
  calc
    (∫ y, (L U.1 y)^2) ≤ ∫ y, r⁻¹^2 * F (r⁻¹ • (y-x)) := by
      apply integral_mono hu (hscale.const_mul _)
      intro y
      let z := r⁻¹ • (y-x)
      change (L (rescaleTest v x hr).1 y)^2 ≤ r⁻¹^2 * F z
      rw [L_rescaleTest]
      have hΔ : (∑ j : Fin n, D j (D j v.1) z) = v.1 z - L v.1 z := by
        simp [L]
      change (r * v.1 z - r⁻¹ * ∑ j : Fin n, D j (D j v.1) z)^2 ≤ _
      rw [hΔ]
      change (r * v.1 z - r⁻¹ * (v.1 z - L v.1 z))^2 ≤ r⁻¹^2 * F z
      dsimp only [F]
      rw [← mul_pow, ← sq_abs (r * v.1 z - r⁻¹ * (v.1 z - L v.1 z))]
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_nonneg (inv_nonneg.mpr hr.le), mul_add]
      have hri : r ≤ r⁻¹ := hr1.trans (one_le_inv₀ hr |>.mpr hr1)
      exact add_le_add (mul_le_mul_of_nonneg_right hri (abs_nonneg _)) le_rfl
    _ = (∫ y, F y) * r^(n-2) := by
      rw [integral_const_mul, integral_sub_right_eq_self (fun y => F (r⁻¹ • y)) x,
        Measure.integral_comp_inv_smul_of_nonneg volume F hr.le,
        finrank_euclideanSpace_fin, smul_eq_mul]
      have he : n = n-2+2 := by omega
      have hp : r^n = r^(n-2) * r^2 := (congrArg (fun k : ℕ => r^k) he).trans
        (pow_add r (n-2) 2)
      rw [hp]
      field_simp <;> ring

/-- Capacity domination yields the required ball growth at radii at most one. -/
theorem capacity_ball_growth {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : E n → ℝ) (A : ℝ≥0∞),
      capacityBound i a A → ∀ (x : E n) (r : ℝ), 0 < r → r ≤ 1 →
      mass a (Metric.ball x r) ≤ A * ENNReal.ofReal (C * r^(n-2)) := by
  obtain ⟨v, hv⟩ := exists_admissible i (isCompact_closedBall (0 : E n) 1)
  obtain ⟨C, hC, hscale⟩ := energy_rescaleTest_le hn v
  refine ⟨C, hC, ?_⟩
  intro a A hA x r hr hr1
  let U := rescaleTest v x hr
  have hU : ∀ y ∈ Metric.closedBall x r, 1 ≤ D i U.1 y := by
    intro y hy
    rw [D_rescaleTest]
    apply (hv _ ?_).ge
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hr.le), ← dist_eq_norm]
    exact (inv_mul_le_iff₀ hr).2 (by simpa using Metric.mem_closedBall.mp hy)
  have hc : cap i (Metric.closedBall x r) ≤ energy U :=
    iInf_le (fun u : {u : Test n // ∀ y ∈ Metric.closedBall x r, 1 ≤ D i u.1 y} =>
      energy u.1) ⟨U, hU⟩
  calc
    mass a (Metric.ball x r) ≤ mass a (Metric.closedBall x r) :=
      lintegral_mono_set Metric.ball_subset_closedBall
    _ ≤ A * cap i (Metric.closedBall x r) := hA _ (isCompact_closedBall x r)
    _ ≤ A * ENNReal.ofReal (C * r^(n-2)) := mul_le_mul_of_nonneg_left (hc.trans (hscale x r hr hr1)) bot_le

/-- A fixed compact support template, such as the closure of a unit cube,
gives the growth bound at every radius uniformly over translations. -/
theorem capacity_ball_growth_of_supported {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    {K : Set (E n)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : E n → ℝ) (A : ℝ≥0∞) (z : E n),
      capacityBound i a A → (∀ y, y - z ∉ K → a y = 0) →
      ∀ (x : E n) (r : ℝ), 0 < r →
      mass a (Metric.ball x r) ≤ A * ENNReal.ofReal (C * r^(n-2)) := by
  obtain ⟨c, hc, hg⟩ := capacity_ball_growth hn i
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover (fun x => Metric.ball x 1)
    (fun _ => Metric.isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self zero_lt_one⟩)
  classical
  let C : ℝ := max (1 : ℝ) (S.card : ℝ) * c
  have hcC : c ≤ C := by
    simpa only [one_mul, C] using mul_le_mul_of_nonneg_right
      (le_max_left 1 (S.card : ℝ)) hc
  refine ⟨C, hc.trans hcC, ?_⟩
  intro a A z ha hs x r hr
  by_cases hr1 : r ≤ 1
  · exact (hg a A ha x r hr hr1).trans <|
      mul_le_mul_of_nonneg_left
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcC (by positivity))) bot_le
  let ν : Measure (E n) := volume.withDensity fun y => ENNReal.ofReal ((a y)^2)
  let U := ⋃ j ∈ S, Metric.ball (z+j) (1 : ℝ)
  have hU : MeasurableSet U := by
    exact S.measurableSet_biUnion fun _ _ => Metric.isOpen_ball.measurableSet
  have hzero : ν Uᶜ = 0 := by
    rw [withDensity_apply _ hU.compl]
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hU.compl] with y hy
    have hyK : y-z ∉ K := by
      intro hyK
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hS hyK)
      obtain ⟨hjS, hjb⟩ := mem_iUnion.mp hj
      apply hy
      refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjS, ?_⟩⟩
      rw [Metric.mem_ball, dist_eq_norm] at hjb ⊢
      have he : y - (z+j) = y - z - j := by abel
      rwa [he]
    simp [hs y hyK]
  have hν (p : E n) (s : ℝ) :
      ν (Metric.ball p s) = mass a (Metric.ball p s) :=
    withDensity_apply _ Metric.isOpen_ball.measurableSet
  rw [← hν]
  calc
    ν (Metric.ball x r) ≤ ν univ := measure_mono (subset_univ _)
    _ = ν U := (measure_of_measure_compl_eq_zero hzero).symm
    _ ≤ ∑ j ∈ S, ν (Metric.ball (z+j) 1) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ S, A * ENNReal.ofReal c := by
      apply Finset.sum_le_sum
      intro j _
      rw [hν]
      simpa using hg a A ha (z+j) 1 zero_lt_one le_rfl
    _ ≤ A * ENNReal.ofReal (C * r^(n-2)) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg S.card)]
      apply mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) bot_le
      have ht : (S.card : ℝ) * c ≤ C := mul_le_mul_of_nonneg_right (le_max_right _ _) hc
      have hrn : 1 ≤ r^(n-2) := one_le_pow₀ (le_of_not_ge hr1)
      exact ht.trans (by simpa using mul_le_mul_of_nonneg_left hrn (hc.trans hcC))

end Mazya60.DirectTarget
#print axioms Mazya60.DirectTarget.L_rescaleTest

#print axioms Mazya60.DirectTarget.energy_rescaleTest_le

#print axioms Mazya60.DirectTarget.capacity_ball_growth

#print axioms Mazya60.DirectTarget.capacity_ball_growth_of_supported
