import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Concrete target specification for the Version 2 manuscript.
These definitions deliberately use EuclideanSpace throughout.
The propositions `RestrictedTestingGoal`, `Problem60Goal` and
`QuantitativeGoal` are TARGETS, not proved theorems or assumed axioms.
The proved implications below use these concrete definitions. -/
open Set MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace ContDiff Topology
noncomputable section
namespace Mazya60.DirectTarget

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Test (n : ℕ) :=
  {u : E n → ℝ // ContDiff ℝ ∞ u ∧ HasCompactSupport u}

def D {n : ℕ} (i : Fin n) (u : E n → ℝ) (x : E n) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

def L {n : ℕ} (u : E n → ℝ) (x : E n) : ℝ :=
  u x - ∑ j : Fin n, D j (D j u) x

def energy {n : ℕ} (u : Test n) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((L u.1 x)^2) ∂(volume : Measure (E n))

def mass {n : ℕ} (a : E n → ℝ) (K : Set (E n)) : ℝ≥0∞ :=
  ∫⁻ x in K, ENNReal.ofReal ((a x)^2) ∂(volume : Measure (E n))

def cap {n : ℕ} (i : Fin n) (K : Set (E n)) : ℝ≥0∞ :=
  ⨅ u : {v : Test n // ∀ x ∈ K, 1 ≤ D i v.1 x}, energy u.1

def strongBound {n : ℕ} (i : Fin n) (a : E n → ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ u : Test n,
    (∫⁻ x, ENNReal.ofReal ((a x * D i u.1 x)^2) ∂(volume : Measure (E n))) ≤ C * energy u

def capacityBound {n : ℕ} (i : Fin n) (a : E n → ℝ) (A : ℝ≥0∞) : Prop :=
  ∀ K, IsCompact K → mass a K ≤ A * cap i K

def weakBound {n : ℕ} (i : Fin n) (a : E n → ℝ) (W : ℝ≥0∞) : Prop :=
  ∀ (u : Test n) (t : ℝ), 0 < t →
    mass a {x | t < |D i u.1 x|} ≤ W * (energy u / ENNReal.ofReal (t^2))

def locallySquareIntegrable {n : ℕ} (a : E n → ℝ) : Prop :=
  ∀ K, IsCompact K → mass a K < ⊤

def phase {n : ℕ} (x ξ : E n) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * @inner ℝ (E n) _ x ξ) : ℂ) * Complex.I)

def symbol {n : ℕ} (i : Fin n) (ξ : E n) : ℝ :=
  ((2 * Real.pi)^2 * (ξ i)^2) / (1 + (2 * Real.pi)^2 * ‖ξ‖^2)^2

def restrictedTransform {n : ℕ} (a : E n → ℝ) (K : Set (E n)) (ξ : E n) : ℂ :=
  ∫ x in K, phase x ξ * (↑((a x)^2) : ℂ) ∂(volume : Measure (E n))

def restrictedEnergy {n : ℕ} (i : Fin n) (a : E n → ℝ) (K : Set (E n)) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (symbol i ξ * ‖restrictedTransform a K ξ‖^2)
    ∂(volume : Measure (E n))

def fourierBound {n : ℕ} (i : Fin n) (a : E n → ℝ) (J : ℝ≥0∞) : Prop :=
  locallySquareIntegrable a ∧ ∀ K, IsCompact K → restrictedEnergy i a K ≤ J * mass a K

/-- The four equivalent finite-bound formulations of Theorem 1.
Positive finite constants are used for existence, without losing the
zero-operator case (one may always increase a bound). -/
def HasFiniteBound (P : ℝ≥0∞ → Prop) : Prop := ∃ C, C ≠ 0 ∧ C ≠ ⊤ ∧ P C

def Problem60Goal : Prop :=
  ∀ (n : ℕ), 3 < n → ∀ (i : Fin n) (a : E n → ℝ), Measurable a →
    (HasFiniteBound (strongBound i a) ↔ HasFiniteBound (fourierBound i a)) ∧
    (HasFiniteBound (strongBound i a) ↔ HasFiniteBound (weakBound i a)) ∧
    (HasFiniteBound (strongBound i a) ↔ HasFiniteBound (capacityBound i a))

/-- The hard quantitative implication. C depends only on n, not a or A. -/
def QuantitativeGoal : Prop :=
  ∀ n : ℕ, 3 < n → ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
    ∀ (i : Fin n) (a : E n → ℝ) (A : ℝ≥0∞), Measurable a → A ≠ ⊤ →
      capacityBound i a A → strongBound i a (C*A)

/-- The bounded-density testing goal in the only case needed here:
integer d (in particular d=N-2) and Lipschitz (alpha=1) regularity.
This proposition isolates the kernel form on bounded
measurable real functions, including positivity on all such functions.
No quantitative L2 bound is assumed. Absolute kernel integrability
follows from bounded density and 0<d<N, and must be proved separately. -/
def RestrictedTestingGoal : Prop :=
  ∀ (N d : ℕ), 0 < d → d < N → ∃ C : ℝ, 0 < C ∧
    ∀ (w : E N → ℝ≥0∞) (ν : Measure (E N)) (k : E N → E N → ℝ)
      (G CK J B : ℝ),
    Measurable w → 0 ≤ G → 0 ≤ CK → 0 ≤ J → 0 ≤ B →
    (∀ x, w x ≤ ENNReal.ofReal B) → HasCompactSupport w →
    ν = (volume : Measure (E N)).withDensity w → ν Set.univ < ⊤ →
    Measurable (fun p : E N × E N => k p.1 p.2) →
    (∀ x y, k x y = k y x) → (∀ x, k x x = 0) →
    (∀ x r, 0 < r → ν.real (Metric.ball x r) ≤ G*r^d) →
    (∀ x y, x ≠ y → |k x y| ≤ CK / (dist x y)^d) →
    (∀ x z y, x ≠ y → dist x z ≤ dist x y/2 →
      |k x y-k z y| ≤ CK*dist x z/(dist x y)^(d+1)) →
    (∀ f : E N → ℝ, Measurable f → (∃ b : ℝ, ∀ x, |f x| ≤ b) →
      0 ≤ ∫ x, f x * (∫ y, k x y * f y ∂ν) ∂ν) →
    (∀ S : Set (E N), MeasurableSet S →
      (∫ x in S, (∫ y in S, k x y ∂ν) ∂ν) ≤ J*ν.real S) →
    ∀ f : E N → ℝ, Measurable f → (∃ b : ℝ, ∀ x, |f x| ≤ b) →
      (∫ x, (∫ y, k x y * f y ∂ν)^2 ∂ν) ≤
        (C*(J+G*CK))^2 * ∫ x, (f x)^2 ∂ν

/-- The Bessel energy of a smooth compactly supported test is finite. -/
theorem energy_lt_top {n : ℕ} (u : Test n) : energy u < ⊤ := by
  have hD (j : Fin n) : ContDiff ℝ ∞ (D j u.1) :=
    (u.2.1.fderiv_right (m := ∞) (by rfl)).clm_apply contDiff_const
  have hDD (j : Fin n) : Continuous (D j (D j u.1)) :=
    ((hD j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hc : Continuous (L u.1) :=
    u.2.1.continuous.sub (continuous_finsetSum _ fun j _ => hDD j)
  have hs : HasCompactSupport (L u.1) := by
    have hDj (j : Fin n) : tsupport (D j u.1) ⊆ tsupport u.1 :=
      tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)
    apply u.2.2.mono'
    intro x hx
    by_contra h
    have hu : u.1 x = 0 := image_eq_zero_of_notMem_tsupport h
    have hDj' (j : Fin n) : D j (D j u.1) x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun h' => h (hDj j (tsupport_fderiv_apply_subset ℝ
        (EuclideanSpace.single j 1) h'))
    exact hx (by simp [L, hu, hDj'])
  have hi : Integrable (fun x => (L u.1 x)^2) (volume : Measure (E n)) :=
    (hc.pow 2).integrable_of_hasCompactSupport (by simpa [pow_two] using hs.mul_left (f := L u.1))
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg
    (L u.1 x))).mp hi.2

/-- A coordinate function times a smooth cutoff is admissible on each compact set. -/
theorem exists_admissible {n : ℕ} (i : Fin n) {K : Set (E n)} (hK : IsCompact K) :
    ∃ u : Test n, ∀ x ∈ K, D i u.1 x = 1 := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : E n)).mp hK.isBounded
  let R := max r 1
  let χ : ContDiffBump (0 : E n) :=
    ⟨R, R + 1, lt_of_lt_of_le zero_lt_one (le_max_right r 1), by linarith⟩
  let coord : E n →L[ℝ] ℝ := EuclideanSpace.proj i
  refine ⟨⟨fun x => coord x * χ x, coord.contDiff.mul χ.contDiff,
    χ.hasCompactSupport.mul_left⟩, ?_⟩
  intro x hx
  have hball : x ∈ Metric.ball (0 : E n) χ.rIn :=
    Metric.ball_subset_ball (le_max_left r 1) (hr hx)
  have heq : (fun y => coord y * χ y) =ᶠ[𝓝 x] coord :=
    (χ.eventuallyEq_one_of_mem_ball hball).mono fun y hy => by
      change χ y = 1 at hy
      change coord y * χ y = coord y
      rw [hy, mul_one]
  change fderiv ℝ (fun y => coord y * χ y) x (EuclideanSpace.single i 1) = 1
  rw [heq.fderiv_eq, coord.fderiv]
  simp [coord, EuclideanSpace.proj, EuclideanSpace.single]

/-- Necessity in the new EuclideanSpace model, with no regularity assumed
of a. Positive finite C is enough for the finite-bound formulation. -/
theorem necessity {n : ℕ} (i : Fin n) (a : E n → ℝ)
    {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hs : strongBound i a C) : capacityBound i a C := by
  intro K hK
  have hcap : mass a K / C ≤ cap i K := by
    unfold cap
    apply le_iInf
    intro u
    apply (ENNReal.div_le_iff hC0 hCtop).2
    have hb : mass a K ≤ ∫⁻ x, ENNReal.ofReal ((a x * D i u.1.1 x)^2)
        ∂(volume : Measure (E n)) := by
      classical
      unfold mass
      rw [← lintegral_indicator hK.measurableSet]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
        apply ENNReal.ofReal_le_ofReal
        have hg := u.2 x hx
        have hsq : (1 : ℝ) ≤ (D i u.1.1 x)^2 := by
          nlinarith [sq_nonneg (D i u.1.1 x - 1)]
        rw [mul_pow]
        calc
          (a x)^2 = (a x)^2 * 1 := by ring
          _ ≤ (a x)^2 * (D i u.1.1 x)^2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      · simp [hx]
    exact hb.trans (by simpa only [mul_comm] using hs u.1)
  simpa only [mul_comm] using (ENNReal.div_le_iff hC0 hCtop).1 hcap

/-- Directional capacity is finite on compact sets. -/
theorem cap_lt_top {n : ℕ} (i : Fin n) {K : Set (E n)} (hK : IsCompact K) :
    cap i K < ⊤ := by
  obtain ⟨u, hu⟩ := exists_admissible i hK
  have hv : ∀ x ∈ K, 1 ≤ D i u.1 x := fun x hx => (hu x hx).ge
  let v : {v : Test n // ∀ x ∈ K, 1 ≤ D i v.1 x} := ⟨u, hv⟩
  have hcap : cap i K ≤ energy u := by
    unfold cap
    exact iInf_le (fun v : {v : Test n // ∀ x ∈ K, 1 ≤ D i v.1 x} => energy v.1) v
  exact hcap.trans_lt (energy_lt_top u)

/-- A finite capacity bound forces local square integrability. -/
theorem locallySquareIntegrable_of_capacity {n : ℕ} (i : Fin n) (a : E n → ℝ)
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (h : capacityBound i a A) :
    locallySquareIntegrable a :=
  fun K hK => (h K hK).trans_lt (ENNReal.mul_lt_top hA.lt_top (cap_lt_top i hK))

/-- The squared strong estimate gives the weak estimate with the same constant. -/
theorem weak_of_strong {n : ℕ} (i : Fin n) (a : E n → ℝ)
    {C : ℝ≥0∞} (hs : strongBound i a C) : weakBound i a C := by
  intro u t ht
  have hD : Continuous (D i u.1) :=
    (u.2.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hset : MeasurableSet {x | t < |D i u.1 x|} :=
    measurableSet_lt measurable_const hD.abs.measurable
  have hpos : 0 < t ^ 2 := by positivity
  have ht0 : ENNReal.ofReal (t ^ 2) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hpos)
  have hb : mass a {x | t < |D i u.1 x|} * ENNReal.ofReal (t ^ 2) ≤ C * energy u := by
    unfold mass
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    rw [← lintegral_indicator hset]
    refine le_trans (lintegral_mono ?_) (hs u)
    intro x
    by_cases hx : x ∈ {x | t < |D i u.1 x|}
    · rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (sq_nonneg _)]
      change ENNReal.ofReal ((a x)^2 * t^2) ≤ ENNReal.ofReal ((a x * D i u.1 x)^2)
      rw [mul_pow]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      change t < |D i u.1 x| at hx
      simpa only [sq_abs] using (pow_le_pow_left₀ ht.le hx.le 2)
    · simp [hx]
  have h := (ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl ENNReal.ofReal_ne_top)).2 hb
  simpa only [div_eq_mul_inv, mul_assoc] using h

/-- Scaling a test scales its directional derivative. -/
private theorem D_smul {n : ℕ} (j : Fin n) (c : ℝ) (f : E n → ℝ) :
    D j (c • f) = c • D j f := by
  funext x
  simp [D, fderiv_const_smul_field]

private def scaleTest {n : ℕ} (c : ℝ) (u : Test n) : Test n :=
  ⟨c • u.1, u.2.1.const_smul c, u.2.2.smul_left⟩

private theorem energy_scaleTest {n : ℕ} (c : ℝ) (u : Test n) :
    energy (scaleTest c u) = ENNReal.ofReal (c^2) * energy u := by
  have hL (x : E n) : L (c • u.1) x = c * L u.1 x := by
    simp [L, D_smul, Finset.mul_sum, mul_sub]
  unfold energy
  change (∫⁻ x, ENNReal.ofReal ((L (c • u.1) x)^2)) = _
  simp_rw [hL, mul_pow, ENNReal.ofReal_mul (sq_nonneg c)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- For a positive threshold the closed one-sided superlevel set is already compact. -/
theorem oneSidedWeak_of_capacity {n : ℕ} (i : Fin n) (a : E n → ℝ)
    {A : ℝ≥0∞} (h : capacityBound i a A) (u : Test n) {t : ℝ} (ht : 0 < t) :
    mass a {x | t ≤ D i u.1 x} ≤ A * (energy u / ENNReal.ofReal (t^2)) := by
  let K := {x | t ≤ D i u.1 x}
  have hD : Continuous (D i u.1) :=
    (u.2.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsupport : HasCompactSupport (D i u.1) :=
    HasCompactSupport.fderiv_apply ℝ u.2.2 (EuclideanSpace.single i 1)
  have hK : IsCompact K := hsupport.of_isClosed_subset
    (isClosed_le continuous_const hD) (fun x hx => by
      by_contra hn
      have hz : D i u.1 x = 0 := image_eq_zero_of_notMem_tsupport hn
      exact ht.not_ge (hz ▸ hx))
  let v := scaleTest t⁻¹ u
  have hadm : ∀ x ∈ K, 1 ≤ D i v.1 x := by
    intro x hx
    change 1 ≤ D i (t⁻¹ • u.1) x
    rw [D_smul]
    change 1 ≤ t⁻¹ * D i u.1 x
    rw [← div_eq_inv_mul]
    change t ≤ D i u.1 x at hx
    exact (le_div_iff₀ ht).2 (by simpa only [one_mul] using hx)
  let vK : {v : Test n // ∀ x ∈ K, 1 ≤ D i v.1 x} := ⟨v, hadm⟩
  have hcap : cap i K ≤ energy v :=
    iInf_le (fun v : {v : Test n // ∀ x ∈ K, 1 ≤ D i v.1 x} => energy v.1) vK
  calc
    mass a K ≤ A * cap i K := h K hK
    _ ≤ A * energy v := mul_le_mul_right hcap A
    _ = _ := by
      rw [energy_scaleTest, inv_pow, ENNReal.ofReal_inv_of_pos (by positivity : 0 < t^2)]
      rw [ENNReal.div_eq_inv_mul]

/-- Capacity domination controls both signs, with the manuscript's factor of two. -/
theorem weak_of_capacity {n : ℕ} (i : Fin n) (a : E n → ℝ)
    {A : ℝ≥0∞} (h : capacityBound i a A) : weakBound i a (2 * A) := by
  intro u t ht
  let P := {x | t ≤ D i u.1 x}
  let N := {x | t ≤ D i (scaleTest (-1) u).1 x}
  have hp : mass a P ≤ A * (energy u / ENNReal.ofReal (t^2)) :=
    oneSidedWeak_of_capacity i a h u ht
  have hn : mass a N ≤ A * (energy u / ENNReal.ofReal (t^2)) := by
    have hn := oneSidedWeak_of_capacity i a h (scaleTest (-1) u) ht
    simpa [N, energy_scaleTest] using hn
  have hsub : {x | t < |D i u.1 x|} ⊆ P ∪ N := by
    intro x hx
    change t < |D i u.1 x| at hx
    rcases lt_abs.mp hx with hpos | hneg
    · exact Or.inl hpos.le
    · right
      change t ≤ D i ((-1 : ℝ) • u.1) x
      rw [D_smul]
      change t ≤ (-1 : ℝ) * D i u.1 x
      linarith
  calc
    mass a {x | t < |D i u.1 x|} ≤ mass a (P ∪ N) := lintegral_mono_set hsub
    _ ≤ mass a P + mass a N := lintegral_union_le _ _ _
    _ ≤ _ := by
      rw [mul_assoc, two_mul]
      exact add_le_add hp hn

/-- Passing to thresholds below one recovers compact domination with the same constant. -/
theorem capacity_of_weak {n : ℕ} (i : Fin n) (a : E n → ℝ)
    {W : ℝ≥0∞} (hW0 : W ≠ 0) (hWtop : W ≠ ⊤)
    (hw : weakBound i a W) : capacityBound i a W := by
  intro K _
  apply (ENNReal.div_le_iff' hW0 hWtop).mp
  unfold cap
  apply le_iInf
  intro u
  apply (ENNReal.div_le_iff' hW0 hWtop).mpr
  apply ENNReal.le_of_forall_lt_one_mul_le
  intro c hc
  by_cases hcz : c = 0
  · simp [hcz]
  have hct : c ≠ ⊤ := ne_of_lt (hc.trans ENNReal.one_lt_top)
  have hcr : c.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hct ENNReal.one_ne_top).mpr hc
  let t := Real.sqrt c.toReal
  have ht : 0 < t := Real.sqrt_pos.2 (ENNReal.toReal_pos hcz hct)
  have ht1 : t < 1 := by
    simpa [t] using Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hcr
  have htc : ENNReal.ofReal (t^2) = c := by
    rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hct]
  have hsub : K ⊆ {x | t < |D i u.1.1 x|} := fun x hx =>
    ht1.trans_le ((u.2 x hx).trans (le_abs_self _))
  have hmono : mass a K ≤ mass a {x | t < |D i u.1.1 x|} :=
    lintegral_mono_set hsub
  have hb := hmono.trans (hw u.1 t ht)
  rw [htc] at hb
  have hb' : mass a K ≤ (W * energy u.1) / c := by
    simpa only [div_eq_mul_inv, mul_assoc] using hb
  simpa only [mul_comm c] using
    (ENNReal.le_div_iff_mul_le (Or.inl hcz) (Or.inl hct)).mp hb'

end Mazya60.DirectTarget
#print axioms Mazya60.DirectTarget.necessity
#print axioms Mazya60.DirectTarget.weak_of_strong
#print axioms Mazya60.DirectTarget.exists_admissible
#print axioms Mazya60.DirectTarget.locallySquareIntegrable_of_capacity
#print axioms Mazya60.DirectTarget.capacity_of_weak
#print axioms Mazya60.DirectTarget.weak_of_capacity
