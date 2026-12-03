import MazyaDirectCapacityTesting
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Compact restricted measures and their Fourier characterization. -/
open Set MeasureTheory Filter
open scoped ENNReal FourierTransform ComplexInnerProductSpace Topology SchwartzMap

noncomputable section
namespace Mazya60.DirectTarget

/-- The real density of the restricted measure on a measurable set. -/
def restrictedDensity {n : ℕ} (a : E n → ℝ) (K : Set (E n)) : E n → ℝ :=
  K.indicator (fun x => (a x)^2)

theorem restrictedDensity_integrable {n : ℕ} {a : E n → ℝ} (ha : Measurable a)
    {K : Set (E n)} (hK : MeasurableSet K) (hfin : mass a K < ⊤) :
    Integrable (restrictedDensity a K) := by
  have hs : IntegrableOn (fun x => (a x)^2) K := by
    refine ⟨(ha.pow_const (2:ℕ)).aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mpr hfin
  exact (integrable_indicator_iff hK).mpr hs

theorem restrictedDensity_nonneg {n : ℕ} (a : E n → ℝ) (K : Set (E n)) (x : E n) :
    0 ≤ restrictedDensity a K x := by
  by_cases hx : x ∈ K <;> simp [restrictedDensity, hx, sq_nonneg]

theorem restrictedEnergy_eq_lintegral_adj {n : ℕ} (i : Fin n) (a : E n → ℝ)
    {K : Set (E n)} (hK : MeasurableSet K) :
    restrictedEnergy i a K =
      ∫⁻ ξ, ENNReal.ofReal (‖adjointFrequency i (fun x => (restrictedDensity a K x : ℂ)) ξ‖^2) := by
  unfold restrictedEnergy
  apply lintegral_congr
  intro ξ
  rw [adjointFrequency_norm_sq, restrictedTransform_eq_fourier a hK]
  have he : (K.indicator fun x => ((a x)^2 : ℂ)) =
      fun x => (restrictedDensity a K x : ℂ) := by
    funext x
    by_cases hx : x ∈ K <;> simp [restrictedDensity, hx]
  rw [he]

private theorem real_directional_pairing_le_restrictedEnergy {n : ℕ} (i : Fin n) (u : Test n)
    {a : E n → ℝ} (ha : Measurable a) {K : Set (E n)} (hK : MeasurableSet K)
    (hfin : mass a K < ⊤) (hJ : restrictedEnergy i a K < ⊤) :
    (∫ x, restrictedDensity a K x * D i u.1 x)^2 ≤
      (restrictedEnergy i a K).toReal * (energy u).toReal := by
  let σ (x : E n) : ℂ := restrictedDensity a K x
  have hσ : Integrable σ := (restrictedDensity_integrable ha hK hfin).ofReal
  have hFour : Continuous (𝓕 σ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hσ
  have hf : Continuous (adjointFrequency i σ) :=
    (derivativeMultiplier_continuous i).star.mul hFour
  have hi : Integrable (fun ξ => ‖adjointFrequency i σ ξ‖^2) := by
    refine ⟨(hf.norm.pow 2).aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mpr
    exact (restrictedEnergy_eq_lintegral_adj i a hK) ▸ hJ
  have hl : MemLp (adjointFrequency i σ) 2 :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hi
  have he : (restrictedEnergy i a K).toReal =
      ∫ ξ : E n, symbol i ξ * ‖𝓕 σ ξ‖^2 := by
    rw [restrictedEnergy_eq_lintegral_adj i a hK, ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun _ => sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    simp only [adjointFrequency_norm_sq]
  have hd := directional_pairing_le_spectral_energy_of_memLp i u hσ hl
  have hpair : (∫ x : E n, ⟪σ x, (D i u.1 x : ℂ)⟫) =
      (↑(∫ x, restrictedDensity a K x * D i u.1 x) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change ⟪σ x, (D i u.1 x : ℂ)⟫ =
        (↑(restrictedDensity a K x * D i u.1 x) : ℂ)
      simp [σ, RCLike.inner_apply, mul_comm]
  rw [hpair, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← he] at hd
  exact hd

/-- The Fourier testing constant also bounds the directional capacity constant. -/
theorem capacity_of_fourier {n : ℕ} (i : Fin n) (a : E n → ℝ)
    (ha : Measurable a) {J : ℝ≥0∞} (hJ : J ≠ ⊤) (h : fourierBound i a J) :
    capacityBound i a J := by
  intro K hK
  have hfin := h.1 K hK
  have hE := h.2 K hK
  have hEfin := hE.trans_lt (ENNReal.mul_lt_top hJ.lt_top hfin)
  by_cases hzero : mass a K = 0
  · simp [hzero]
  have hmass : 0 < (mass a K).toReal := ENNReal.toReal_pos hzero hfin.ne
  have hs := restrictedDensity_integrable ha hK.measurableSet hfin
  have hσ : (∫ x, restrictedDensity a K x) = (mass a K).toReal := by
    rw [eq_comm, ← ENNReal.toReal_ofReal (integral_nonneg (restrictedDensity_nonneg a K)),
      ofReal_integral_eq_lintegral_ofReal hs
        (Filter.Eventually.of_forall (restrictedDensity_nonneg a K))]
    rw [mass, ← lintegral_indicator hK.measurableSet, restrictedDensity]
    congr 1
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ K <;> simp [hx]
  have hh (u : Test n) (hu : ∀ x ∈ K, 1 ≤ D i u.1 x) :
      mass a K ≤ J * energy u := by
    let f := D i u.1
    let M := SchwartzMap.seminorm ℝ 0 0 (complexTest (derivativeTest u i))
    have hfb (x : E n) : |f x| ≤ M := by
      have hb := SchwartzMap.norm_le_seminorm ℝ (complexTest (derivativeTest u i)) x
      rw [complexTest_apply, Complex.norm_real, Real.norm_eq_abs] at hb
      exact hb
    have hfm : Measurable f := (derivativeTest u i).2.1.continuous.measurable
    have hsm : Measurable (restrictedDensity a K) :=
      (ha.pow_const (2:ℕ)).indicator hK.measurableSet
    have hp : Integrable (fun x => restrictedDensity a K x * f x) := by
      apply (hs.const_mul M).mono' (hsm.mul hfm).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun x => by
        change ‖restrictedDensity a K x * f x‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (restrictedDensity_nonneg a K x)]
        exact (mul_le_mul_of_nonneg_left (hfb x) (restrictedDensity_nonneg a K x)).trans_eq (mul_comm _ _)
    have hlow : (mass a K).toReal ≤ ∫ x, restrictedDensity a K x * f x := by
      rw [← hσ]
      apply integral_mono hs hp
      intro x
      by_cases hx : x ∈ K
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left (hu x hx) (restrictedDensity_nonneg a K x)
      · simp [restrictedDensity, hx]
    have hsquare := (sq_le_sq₀ hmass.le (hmass.le.trans hlow)).mpr hlow
    have he' := ENNReal.toReal_mono (ENNReal.mul_ne_top hJ hfin.ne) hE
    rw [ENNReal.toReal_mul] at he'
    have hh := hsquare.trans ((real_directional_pairing_le_restrictedEnergy i u ha
      hK.measurableSet hfin hEfin).trans (mul_le_mul_of_nonneg_right he' ENNReal.toReal_nonneg))
    have hmle := (mul_le_mul_iff_of_pos_right hmass).mp
      (show (mass a K).toReal * (mass a K).toReal ≤
        (J.toReal * (energy u).toReal) * (mass a K).toReal by
          simpa only [pow_two, mul_right_comm J.toReal] using hh)
    rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_toReal hJ,
      ← ENNReal.ofReal_toReal (energy_lt_top u).ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hmle
  obtain ⟨v, hv⟩ := exists_admissible i hK
  letI : Nonempty {u : Test n // ∀ x ∈ K, 1 ≤ D i u.1 x} :=
    ⟨⟨v, fun x hx => (hv x hx).ge⟩⟩
  unfold cap
  rw [ENNReal.mul_iInf]
  · exact le_iInf fun u => hh u.1 u.2
  · simp [hJ]

private theorem fourier_min_tendsto {n : ℕ} {σ : E n → ℝ}
    (hσ : Integrable σ) (hσm : Measurable σ) (h0 : ∀ x, 0 ≤ σ x) (ξ : E n) :
    Tendsto (fun N : ℕ => 𝓕 (fun x => (Complex.ofReal (min (σ x) (N : ℝ)))) ξ)
      atTop (𝓝 (𝓕 (fun x => (σ x : ℂ)) ξ)) := by
  have hphase : Continuous (fun x : E n => Complex.exp ((↑(-2 * Real.pi * inner ℝ x ξ) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
  simp_rw [Real.fourier_eq']
  apply tendsto_integral_filter_of_dominated_convergence σ
  · exact Filter.Eventually.of_forall fun N =>
      (hphase.measurable.smul
        (Complex.continuous_ofReal.measurable.comp (hσm.min measurable_const))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun N => Filter.Eventually.of_forall fun x => by
      rw [norm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, Real.exp_zero,
        one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_min (h0 x) (Nat.cast_nonneg N))]
      exact min_le_left _ _
  · exact hσ
  · exact Filter.Eventually.of_forall fun x => by
      obtain ⟨N, hN⟩ := exists_nat_ge (σ x)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with M hM
      rw [min_eq_left (hN.trans (Nat.cast_le.mpr hM))]

private theorem restrictedEnergy_le_of_truncation {n : ℕ} (i : Fin n)
    (a : E n → ℝ) (ha : Measurable a) {K : Set (E n)} (hK : MeasurableSet K)
    (hfin : mass a K < ⊤) (B : ℝ≥0∞)
    (hB : ∀ N : ℕ, (∫⁻ ξ, ENNReal.ofReal
      (‖adjointFrequency i (fun x => (Complex.ofReal (min (restrictedDensity a K x) (N:ℝ)))) ξ‖^2)) ≤ B) :
    restrictedEnergy i a K ≤ B := by
  let σ := restrictedDensity a K
  let σN (N : ℕ) (x : E n) : ℂ := Complex.ofReal (min (σ x) (N:ℝ))
  let F (N : ℕ) (ξ : E n) := ENNReal.ofReal (‖adjointFrequency i (σN N) ξ‖^2)
  have hm : Measurable σ := (ha.pow_const (2:ℕ)).indicator hK
  have hi := restrictedDensity_integrable ha hK hfin
  have h0 := restrictedDensity_nonneg a K
  have hFN (N : ℕ) : Measurable (F N) := by
    have hiN : Integrable (σN N) := hi.mono'
      (Complex.continuous_ofReal.measurable.comp (hm.min measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        change ‖(Complex.ofReal (min (σ x) (N:ℝ)))‖ ≤ σ x
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_min (h0 x) (Nat.cast_nonneg N))]
        exact min_le_left _ _)
    have hFour : Continuous (𝓕 (σN N)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hiN
    exact ((derivativeMultiplier_continuous i).star.mul hFour).norm.pow 2 |>.measurable.ennreal_ofReal
  have hlim (ξ : E n) : liminf (fun N => F N ξ) atTop =
      ENNReal.ofReal (‖adjointFrequency i (fun x => (σ x : ℂ)) ξ‖^2) := by
    have h := (tendsto_const_nhds (x := star (derivativeMultiplier i ξ))).mul
      (fourier_min_tendsto hi hm h0 ξ)
    exact ((ENNReal.continuous_ofReal.continuousAt.tendsto).comp (h.norm.pow 2)).liminf_eq
  rw [restrictedEnergy_eq_lintegral_adj i a hK]
  calc
    _ = ∫⁻ ξ, liminf (fun N => F N ξ) atTop := lintegral_congr fun ξ => (hlim ξ).symm
    _ ≤ liminf (fun N => ∫⁻ ξ, F N ξ) atTop := lintegral_liminf_le hFN
    _ ≤ B := by
      rw [Filter.liminf_eq_iSup_iInf_of_nat]
      exact iSup_le fun N => iInf_le_of_le N (iInf_le_of_le le_rfl (hB N))

private theorem lintegral_restrictedDensity {n : ℕ} (a : E n → ℝ)
    {K : Set (E n)} (hK : MeasurableSet K) :
    (∫⁻ x, ENNReal.ofReal (restrictedDensity a K x)) = mass a K := by
  rw [mass, ← lintegral_indicator hK]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ K <;> simp [restrictedDensity, hx]

private theorem fourier_of_truncated_pairing {n : ℕ} (i : Fin n) (a : E n → ℝ)
    (ha : Measurable a) (hloc : locallySquareIntegrable a)
    {J : ℝ≥0∞} (hJ : J ≠ ⊤)
    (hTest : ∀ (b : E n → ℝ), Measurable b → (∀ x, (b x)^2 ≤ (a x)^2) →
      ∀ (ν : Measure (E n)) [IsFiniteMeasure ν],
        ν = volume.withDensity (fun x => ENNReal.ofReal ((b x)^2)) →
        ∀ u : Test n, |∫ x, D i u.1 x ∂ν| ≤
          Real.sqrt (J.toReal * ν.real univ) * Real.sqrt (energy u).toReal) :
    fourierBound i a J := by
  refine ⟨hloc, fun K hK => ?_⟩
  have hKm := hK.measurableSet
  have hfin := hloc K hK
  apply restrictedEnergy_le_of_truncation i a ha hKm hfin
  intro N
  let σ (x : E n) := min (restrictedDensity a K x) (N : ℝ)
  let b (x : E n) := Real.sqrt (σ x)
  have h0 (x : E n) : 0 ≤ σ x := le_min (restrictedDensity_nonneg a K x) (Nat.cast_nonneg N)
  have hm : Measurable σ := ((ha.pow_const (2:ℕ)).indicator hKm).min measurable_const
  have hb (x : E n) : (b x)^2 = σ x := Real.sq_sqrt (h0 x)
  have hd (x : E n) : σ x ≤ (a x)^2 := by
    refine (min_le_left _ _).trans ?_
    by_cases hx : x ∈ K <;> simp [restrictedDensity, hx, sq_nonneg]
  let ν : Measure (E n) := volume.withDensity (fun x => ENNReal.ofReal (σ x))
  have hνm : ν univ ≤ mass a K := by
    rw [show ν univ = ∫⁻ x, ENNReal.ofReal (σ x) from by
        change (volume.withDensity (fun x => ENNReal.ofReal (σ x))) univ = _
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ],
      ← lintegral_restrictedDensity a hKm]
    exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hνf : ν univ < ⊤ := hνm.trans_lt hfin
  letI : IsFiniteMeasure ν := ⟨hνf⟩
  have hν : ν = volume.withDensity (fun x => ENNReal.ofReal ((b x)^2)) := by
    dsimp only [ν]
    simp_rw [hb]
  have hσ₁ : Integrable (fun x => (σ x : ℂ)) := by
    apply Integrable.ofReal
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)).mpr
    simpa [ν, withDensity_apply _ MeasurableSet.univ] using hνf
  have hσ₂ : MemLp (fun x => (σ x : ℂ)) 2 := by
    have hcs : HasCompactSupport (fun x => (σ x : ℂ)) := by
      apply hK.of_isClosed_subset isClosed_closure
      apply closure_minimal _ hK.isClosed
      intro x hx
      by_contra hxK
      exact hx (by simp [σ, restrictedDensity, hxK, Nat.cast_nonneg N])
    apply hcs.memLp_of_bound hσ₁.aestronglyMeasurable N
    exact Filter.Eventually.of_forall fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 x)]
      exact min_le_right _ _
  have hpair (u : Test n) : (∫ x, σ x * D i u.1 x) = ∫ x, D i u.1 x ∂ν := by
    have he : ν = volume.withDensity (fun x => ((σ x).toNNReal : ℝ≥0∞)) := rfl
    rw [he, integral_withDensity_eq_integral_smul hm.real_toNNReal]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change σ x * D i u.1 x = ((σ x).toNNReal : ℝ) * D i u.1 x
      rw [Real.coe_toNNReal _ (h0 x)]
  have hh := spectral_energy_le_of_directional_pairing i σ hσ₁ hσ₂
    (B := Real.sqrt (J.toReal * ν.real univ)) (by positivity) (fun u => by
      rw [hpair]
      exact hTest b hm.sqrt (fun x => (hb x).trans_le (hd x)) ν hν u)
  rw [Real.sq_sqrt (by positivity)] at hh
  have hp := memLp_adjointFrequency i hσ₁ hσ₂
  have hi := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  change (∫⁻ ξ, ENNReal.ofReal
    (‖adjointFrequency i (fun x => (σ x : ℂ)) ξ‖^2)) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  simp_rw [adjointFrequency_norm_sq]
  refine (ENNReal.ofReal_le_ofReal hh).trans ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hJ,
    Measure.real, ENNReal.ofReal_toReal hνf.ne]
  exact mul_le_mul_of_nonneg_left hνm bot_le

/-- The Fourier testing bound follows from capacity with the manuscript's factor four. -/
theorem fourier_of_capacity {n : ℕ} (i : Fin n) (a : E n → ℝ)
    (ha : Measurable a) {A : ℝ≥0∞} (hA : A ≠ ⊤) (hcap : capacityBound i a A) :
    fourierBound i a (4*A) := by
  apply fourier_of_truncated_pairing i a ha (locallySquareIntegrable_of_capacity i a hA hcap)
    (ENNReal.mul_ne_top (by norm_num) hA)
  intro b _ hb ν _ hν u
  have hcapb : capacityBound i b A := fun K hK =>
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hb x)).trans (hcap K hK)
  have hh := restricted_directional_pairing_of_capacity i b hA hcapb ν hν u MeasurableSet.univ
  rw [Measure.restrict_univ] at hh
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, mul_assoc,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
  exact hh

private theorem abs_integral_le_sqrt_mass {n : ℕ} (ν : Measure (E n)) [IsFiniteMeasure ν]
    {f : E n → ℝ} (hf : Integrable f ν) (hf₂ : Integrable (fun x => (f x)^2) ν) :
    |∫ x, f x ∂ν| ≤ Real.sqrt ((∫ x, (f x)^2 ∂ν) * ν.real univ) := by
  let q := ν.real univ
  let v := ∫ x, f x ∂ν
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  by_cases hq0 : q = 0
  · have hm := congrArg ENNReal.ofReal hq0
    change ENNReal.ofReal (ν univ).toReal = ENNReal.ofReal 0 at hm
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_zero] at hm
    have hz : ν = 0 := by
      apply Measure.ext
      intro S _
      simpa using measure_mono_null (subset_univ S) hm
    simp [hz]
  have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
  let c := v/q
  have hnonneg : 0 ≤ ∫ x, (f x - c)^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hcalc : (∫ x, (f x-c)^2 ∂ν) = (∫ x, (f x)^2 ∂ν) - (2*c)*v + q*c^2 := by
    calc
      _ = ∫ x, ((f x)^2 - (2*c)*f x) + c^2 ∂ν := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          change (f x-c)^2 = _
          ring
      _ = (∫ x, (f x)^2 - (2*c)*f x ∂ν) + ∫ _x, c^2 ∂ν :=
        integral_add (hf₂.sub (hf.const_mul _)) (integrable_const _)
      _ = _ := by
        have hsub : (∫ x, (f x)^2 - (2*c)*f x ∂ν) =
            (∫ x, (f x)^2 ∂ν) - ∫ x, (2*c)*f x ∂ν := integral_sub hf₂ (hf.const_mul _)
        rw [hsub, integral_const_mul, integral_const, smul_eq_mul]
  rw [hcalc] at hnonneg
  have hc : q*c = v := by dsimp [c]; field_simp
  have hsq : v^2 ≤ (∫ x, (f x)^2 ∂ν) * q := by
    apply sub_nonneg.mp
    calc
      0 ≤ q * ((∫ x, (f x)^2 ∂ν) - (2*c)*v + q*c^2) := mul_nonneg hq hnonneg
      _ = (∫ x, (f x)^2 ∂ν) * q - 2*(q*c)*v + (q*c)^2 := by ring
      _ = _ := by rw [hc]; ring
  exact Real.le_sqrt_of_sq_le (by simpa [v, sq_abs] using hsq)

/-- A strong estimate controls the Fourier testing constant with no loss. -/
theorem fourier_of_strong {n : ℕ} (i : Fin n) (a : E n → ℝ)
    (ha : Measurable a) {C : ℝ≥0∞} (hC0 : C ≠ 0) (hC : C ≠ ⊤)
    (h : strongBound i a C) : fourierBound i a C := by
  apply fourier_of_truncated_pairing i a ha
    (locallySquareIntegrable_of_capacity i a hC (necessity i a hC0 hC h)) hC
  intro b hb hdom ν _ hν u
  have hc : Continuous (D i u.1) := (derivativeTest u i).2.1.continuous
  have hs : HasCompactSupport (D i u.1) := (derivativeTest u i).2.2
  have hi : Integrable (D i u.1) ν := hc.integrable_of_hasCompactSupport hs
  have hi₂ : Integrable (fun x => (D i u.1 x)^2) ν :=
    (hc.pow 2).integrable_of_hasCompactSupport (by simpa [pow_two] using hs.mul_left (f := D i u.1))
  have hmD : Measurable (fun x => ENNReal.ofReal ((D i u.1 x)^2)) :=
    (hc.pow 2).measurable.ennreal_ofReal
  have hlin : (∫⁻ x, ENNReal.ofReal ((D i u.1 x)^2) ∂ν) ≤ C * energy u := by
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ (hb.pow_const (2:ℕ)).ennreal_ofReal hmD]
    refine (lintegral_mono fun x => ?_).trans (h u)
    change ENNReal.ofReal ((b x)^2) * ENNReal.ofReal ((D i u.1 x)^2) ≤
      ENNReal.ofReal ((a x * D i u.1 x)^2)
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hdom x)) bot_le
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hC (energy_lt_top u).ne) hlin
  rw [← ofReal_integral_eq_lintegral_ofReal hi₂
    (Filter.Eventually.of_forall fun _ => sq_nonneg _), ENNReal.toReal_ofReal
      (integral_nonneg fun _ => sq_nonneg _), ENNReal.toReal_mul] at hreal
  refine (abs_integral_le_sqrt_mass ν hi hi₂).trans ?_
  rw [← Real.sqrt_mul (by positivity : 0 ≤ C.toReal * ν.real univ), mul_right_comm]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hreal ENNReal.toReal_nonneg)

end Mazya60.DirectTarget
#print axioms Mazya60.DirectTarget.capacity_of_fourier

#print axioms Mazya60.DirectTarget.fourier_of_capacity

#print axioms Mazya60.DirectTarget.fourier_of_strong
