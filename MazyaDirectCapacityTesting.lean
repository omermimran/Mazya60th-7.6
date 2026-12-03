import MazyaDirectRestrictedEnergy
import MazyaDirectWeightedBessel
import MazyaLayerCake

/-! The restricted directional functional bound obtained from capacity domination. -/
open Set MeasureTheory
open scoped NNReal FourierTransform ENNReal ContDiff BigOperators

noncomputable section
namespace Mazya60.DirectTarget

private def negTest {n : ℕ} (u : Test n) : Test n :=
  ⟨-u.1, u.2.1.neg, u.2.2.neg⟩

private theorem D_neg_fun {n : ℕ} (i : Fin n) (f : E n → ℝ) :
    D i (-f) = -D i f := by
  funext x
  simp [D, fderiv_neg]

private theorem energy_negTest {n : ℕ} (u : Test n) : energy (negTest u) = energy u := by
  unfold energy
  congr 1
  ext x
  have hL : L (-u.1) x = -L u.1 x := by
    simp only [L, Pi.neg_apply, D_neg_fun, Finset.sum_neg_distrib]
    ring
  change ENNReal.ofReal ((L (-u.1) x)^2) = _
  rw [hL, neg_sq]

/-- Exact restricted functional estimate prior to Fourier duality. -/
theorem restricted_directional_pairing_of_capacity {n : ℕ} (i : Fin n) (a : E n → ℝ)
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (ha : capacityBound i a A)
    (ν : Measure (E n)) [IsFiniteMeasure ν]
    (hν : ν = volume.withDensity (fun x => ENNReal.ofReal ((a x)^2)))
    (u : Test n) {S : Set (E n)} (hS : MeasurableSet S) :
    |∫ x in S, D i u.1 x ∂ν| ≤
      2 * Real.sqrt (A.toReal * ν.real S) * Real.sqrt (energy u).toReal := by
  have hD := (derivativeTest u i).2.1.continuous
  have hi : Integrable (D i u.1) ν :=
    hD.integrable_of_hasCompactSupport (derivativeTest u i).2.2
  have hw (v : Test n) (t : ℝ) (ht : 0 < t) :
      ν.real {x | t ≤ D i v.1 x} ≤ A.toReal * (energy v).toReal / t^2 := by
    have hI : A * (energy v / ENNReal.ofReal (t^2)) ≠ ⊤ :=
      ENNReal.mul_ne_top hA
        (ENNReal.div_ne_top (energy_lt_top v).ne (by simp [ht.ne']))
    have he : ν {x | t ≤ D i v.1 x} = mass a {x | t ≤ D i v.1 x} := by
      have hm : MeasurableSet {x | t ≤ D i v.1 x} :=
        measurableSet_le measurable_const (derivativeTest v i).2.1.continuous.measurable
      rw [hν, withDensity_apply _ hm]
      rfl
    have hh := ENNReal.toReal_mono hI (he ▸ oneSidedWeak_of_capacity i a ha v ht)
    simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal (sq_nonneg t), mul_div_assoc] using hh
  refine LayerCake.restricted_L1_energy_bound ν (D i u.1) hi hD.measurable S hS
    ENNReal.toReal_nonneg (Real.sqrt_nonneg _) ?_ ?_
  · intro t ht
    rw [Real.sq_sqrt ENNReal.toReal_nonneg]
    exact hw u t ht
  · intro t ht
    rw [Real.sq_sqrt ENNReal.toReal_nonneg]
    have hn := hw (negTest u) t ht
    rw [energy_negTest] at hn
    simpa [negTest, D_neg_fun] using hn

/-- Diagonal testing with the manuscript's constant (4A) for finite,
bounded densities under capacity domination. -/
theorem weighted_diagonal_testing_of_capacity {n : ℕ} (hn : 0 < n) (i : Fin n)
    (a : E n → ℝ) (w : E n → ℝ≥0) (hw : Measurable w)
    (hwa : ∀ x, (w x : ℝ) = (a x)^2) {B : ℝ}
    (hwb : ∀ x, (w x : ℝ) ≤ B)
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (hcap : capacityBound i a A)
    (ν : Measure (E n)) [IsFiniteMeasure ν]
    (hν : ν = volume.withDensity (fun x => ↑(w x)))
    {S : Set (E n)} (hS : MeasurableSet S) :
    (∫ x in S, (∫ y in S, Bessel.pairKernel i x y ∂ν) ∂ν) ≤
      (4 * A.toReal) * ν.real S := by
  let f := S.indicator (fun _ : E n => (1 : ℝ))
  let σ (x : E n) : ℝ := (w x : ℝ) * f x
  have hwi : Integrable (fun x => (w x : ℝ)) := by
    refine ⟨hw.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    have ht := measure_lt_top ν univ
    rw [hν, withDensity_apply _ MeasurableSet.univ] at ht
    change (∫⁻ x, ‖(w x : ℝ)‖ₑ) < ⊤
    simpa [Real.eNorm_eq_ofReal] using ht
  have hs : σ = S.indicator (fun x => (w x : ℝ)) := by
    funext x
    by_cases hx : x ∈ S <;> simp [σ, f, hx]
  have hσ : Integrable (fun x => (σ x : ℂ)) := by
    rw [hs]
    exact (hwi.indicator hS).ofReal (𝕜 := ℂ)
  have hB : 0 ≤ B := (NNReal.coe_nonneg (w 0)).trans (hwb 0)
  have hb (x : E n) : |σ x| ≤ B := by
    rw [congrFun hs x]
    by_cases hx : x ∈ S <;> simp [hx, hwb x, hB]
  have hl2 : MemLp (fun x => (σ x : ℂ)) 2 := by
    apply (memLp_two_iff_integrable_sq_norm hσ.aestronglyMeasurable).mpr
    apply (hσ.norm.const_mul B).mono' (hσ.aestronglyMeasurable.norm.pow 2)
    exact Filter.Eventually.of_forall fun x => by
      change ‖‖(σ x : ℂ)‖^2‖ ≤ B * ‖(σ x : ℂ)‖
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs, pow_two]
      exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)
  have hν' : ν = volume.withDensity (fun x => ENNReal.ofReal ((a x)^2)) := by
    rw [hν]
    congr 1
    funext x
    rw [← hwa]
    simp
  have hpair (u : Test n) : (∫ x, σ x * D i u.1 x) = ∫ x in S, D i u.1 x ∂ν := by
    rw [hν, restrict_withDensity hS, integral_withDensity_eq_integral_smul hw,
      ← integral_indicator hS]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [congrFun hs x]
      by_cases hx : x ∈ S <;> simp [hx] <;> rfl
  have hnonneg : 0 ≤ A.toReal * ν.real S := by positivity
  have hle := spectral_energy_le_of_directional_pairing i σ hσ hl2
    (B := 2 * Real.sqrt (A.toReal * ν.real S)) (by positivity)
    (fun u => by rw [hpair]; exact restricted_directional_pairing_of_capacity i a hA hcap ν hν' u hS)
  have hform := Bessel.weighted_pairKernel_energy hn i w hw f hσ hl2 hb
  rw [← hν] at hform
  have hi (x : E n) : (∫ y, Bessel.pairKernel i x y * f y ∂ν) =
      ∫ y in S, Bessel.pairKernel i x y ∂ν := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      by_cases hy : y ∈ S <;> simp [f, hy]
  have he : (∫ x, f x * (∫ y, Bessel.pairKernel i x y * f y ∂ν) ∂ν) =
      ∫ x in S, (∫ y in S, Bessel.pairKernel i x y ∂ν) ∂ν := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [hi]
      by_cases hx : x ∈ S <;> simp [f, hx]
  rw [← he, hform]
  change (∫ ξ : E n, symbol i ξ * ‖𝓕 (fun x => (σ x : ℂ)) ξ‖^2) ≤ _
  refine hle.trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hnonneg]
  ring

end Mazya60.DirectTarget
#print axioms Mazya60.DirectTarget.restricted_directional_pairing_of_capacity

#print axioms Mazya60.DirectTarget.weighted_diagonal_testing_of_capacity
