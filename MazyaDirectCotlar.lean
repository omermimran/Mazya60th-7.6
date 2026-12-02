import Mathlib

/-! Version 2, section 3.2: doubling scales and truncations.
For m_j = μ(B(x,5^j r)), set u_j = m_j/(5^j r)^d.
Growth says u_j ≤ G. At a non-doubling scale u_(j+1) > 2*u_j.
The normalized form avoids negative powers in the finite annular sum. -/
open Set Metric MeasureTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
namespace Mazya60.Direct

/-- A bounded sequence with positive initial term cannot double forever. -/
theorem doubling_index (u : ℕ → ℝ) {G : ℝ}
    (h0 : 0 < u 0) (hG : ∀ j, u j ≤ G) :
    ∃ k, u (k+1) ≤ 2 * u k := by
  by_contra! h
  have hg : ∀ j : ℕ, ((j : ℝ) + 1) * u 0 ≤ u j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hu : u 0 ≤ ((j : ℝ) + 1) * u 0 := by
        have hn : 0 ≤ (j : ℝ) * u 0 := by positivity
        nlinarith
      simp only [Nat.cast_succ]
      have hh := h j
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (G / u 0)
  have hh : G < (k : ℝ) * u 0 := (div_lt_iff₀ h0).mp hk
  have hkk := hg k
  have hGG := hG k
  linarith

/-- The first doubling scale, with every preceding scale non-doubling. -/
theorem first_doubling_index (u : ℕ → ℝ) {G : ℝ}
    (h0 : 0 < u 0) (hG : ∀ j, u j ≤ G) :
    ∃ k, u (k+1) ≤ 2 * u k ∧ ∀ j < k, 2 * u j < u (j+1) := by
  classical
  have hex := doubling_index u h0 hG
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro j hj
  exact lt_of_not_ge (Nat.find_min hex hj)

/-- Sum of normalized earlier annular masses before the first good scale.
A finite telescoping inequality replaces the geometric-series formula. -/
theorem pre_doubling_sum (u : ℕ → ℝ) (k : ℕ)
    (hn : ∀ j, 0 ≤ u j) (h : ∀ j < k, 2 * u j ≤ u (j+1)) :
    (∑ j ∈ Finset.range k, u (j+1)) ≤ 2 * u k := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (hn 0)
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hprev : ∀ j < k, 2 * u j ≤ u (j+1) :=
      fun j hj => h j (Nat.lt_succ_of_lt hj)
    have hp := ih hprev
    have hlast := h k (Nat.lt_succ_self k)
    linarith

/-- Including the good scale costs at most 4G. -/
theorem doubling_shell_sum (u : ℕ → ℝ) {G : ℝ}
    (hn : ∀ j, 0 ≤ u j) (h0 : 0 < u 0) (hG : ∀ j, u j ≤ G) :
    ∃ k, u (k+1) ≤ 2 * u k ∧
      (∑ j ∈ Finset.range (k+1), u (j+1)) ≤ 4 * G := by
  obtain ⟨k, hk, hprev⟩ := first_doubling_index u h0 hG
  refine ⟨k, hk, ?_⟩
  rw [Finset.sum_range_succ]
  have hh := pre_doubling_sum u k hn (fun j hj => (hprev j hj).le)
  linarith [hG k]

/-- The normalized doubling argument applied to actual ball masses. The
second conclusion bounds the finite annular majorant in the Cotlar proof. -/
theorem ball_doubling_shell_sum {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (x : X) (d : ℕ) {G r : ℝ} (hr : 0 < r)
    (hm : 0 < μ.real (ball x r))
    (hgrowth : ∀ s > 0, μ.real (ball x s) ≤ G * s^d) :
    ∃ k : ℕ,
      μ.real (ball x (5^(k+1) * r)) ≤ (2 * 5^d) * μ.real (ball x (5^k * r)) ∧
      (∑ j ∈ Finset.range (k+1), μ.real (ball x (5^(j+1) * r)) / (5^j * r)^d)
        ≤ (4 * 5^d) * G := by
  let R (j : ℕ) : ℝ := 5^j * r
  let u (j : ℕ) := μ.real (ball x (R j)) / (R j)^d
  have hR (j : ℕ) : 0 < R j := by dsimp [R]; positivity
  have hpow (j : ℕ) : (R (j+1))^d = (R j)^d * 5^d := by
    have hstep : R (j+1) = R j * 5 := by simp [R, pow_succ]; ring
    rw [hstep, mul_pow]
  have hu (j : ℕ) : 0 ≤ u j := div_nonneg ENNReal.toReal_nonneg (by positivity)
  have hu0 : 0 < u 0 := by simpa [u, R] using div_pos hm (pow_pos hr d)
  have huG (j : ℕ) : u j ≤ G :=
    (div_le_iff₀ (pow_pos (hR j) d)).2 (hgrowth _ (hR j))
  obtain ⟨k, hk, hsum⟩ := doubling_shell_sum u hu hu0 huG
  have hratio (j : ℕ) :
      μ.real (ball x (R (j+1))) / (R j)^d = 5^d * u (j+1) := by
    dsimp only [u]
    rw [hpow]
    field_simp [ne_of_gt (hR j)]
  refine ⟨k, ?_, ?_⟩
  · change μ.real (ball x (R (k+1))) ≤ (2 * 5^d) * μ.real (ball x (R k))
    have h := mul_le_mul_of_nonneg_left hk (show 0 ≤ (5 : ℝ)^d by positivity)
    rw [← hratio] at h
    have hb := (div_le_iff₀ (pow_pos (hR k) d)).1 h
    calc
      _ ≤ (5^d * (2 * u k)) * (R k)^d := hb
      _ = _ := by
        dsimp only [u]
        field_simp [ne_of_gt (hR k)]
        <;> ring
  · change (∑ j ∈ Finset.range (k+1), μ.real (ball x (R (j+1))) / (R j)^d)
      ≤ (4 * 5^d) * G
    simp_rw [hratio]
    rw [← Finset.mul_sum]
    calc
      _ ≤ 5^d * (4 * G) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring

section Truncation

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Truncation of an indicator integral by the complement of an open ball. -/
def truncatedIndicator (μ : Measure X) (K : X → X → ℝ) (F : Set X)
    (r : ℝ) (x : X) : ℝ :=
  ∫ y in F \ ball x r, K x y ∂μ

/-- Joint measurability of the kernel gives measurable truncated indicators. -/
theorem measurable_truncatedIndicator (μ : Measure X) [SFinite μ]
    (K : X → X → ℝ) (hK : Measurable (Function.uncurry K))
    (F : Set X) (hF : MeasurableSet F) (r : ℝ) :
    Measurable (truncatedIndicator μ K F r) := by
  let S : Set (X × X) := {p | p.2 ∈ F ∧ r ≤ dist p.2 p.1}
  have hS : MeasurableSet S := (measurable_snd hF).inter
    (measurableSet_le measurable_const (continuous_snd.dist continuous_fst).measurable)
  have hm := (hK.indicator hS).stronglyMeasurable.integral_prod_right'
    (ν := μ)
  have heq (x : X) :
      (∫ y, S.indicator (Function.uncurry K) (x, y) ∂μ) =
        truncatedIndicator μ K F r x := by
    unfold truncatedIndicator
    rw [← integral_indicator (hF.diff measurableSet_ball)]
    apply integral_congr_ae
    filter_upwards [] with y
    have hs : (x, y) ∈ S ↔ y ∈ F \ ball x r := by
      simp [S, Metric.mem_ball, not_lt]
    by_cases hy : y ∈ F \ ball x r
    · simp [hy, hs.mpr hy, Function.uncurry]
    · simp [hy, hs.not.mpr hy]
  simpa only [heq] using hm.measurable

/-- Integrability gives left continuity of truncation in the radius. -/
theorem continuousWithinAt_truncatedIndicator (μ : Measure X)
    (K : X → X → ℝ) (F : Set X) (hF : MeasurableSet F)
    (x : X) (hK : Integrable (K x) μ) (r : ℝ) :
    ContinuousWithinAt (fun s => truncatedIndicator μ K F s x) (Iic r) r := by
  let S (s : ℝ) := F \ ball x s
  have hS (s : ℝ) : MeasurableSet (S s) := hF.diff measurableSet_ball
  change Tendsto (fun s => ∫ y in S s, K x y ∂μ) (𝓝[Iic r] r)
    (𝓝 (∫ y in S r, K x y ∂μ))
  simp_rw [← integral_indicator (hS _)]
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖K x y‖)
  · exact Eventually.of_forall fun s => hK.aestronglyMeasurable.indicator (hS s)
  · exact Eventually.of_forall fun s => ae_of_all _ fun y => by
      by_cases hy : y ∈ S s <;> simp [hy]
  · exact hK.norm
  · apply ae_of_all
    intro y
    by_cases hy : y ∈ F
    · by_cases hd : r ≤ dist y x
      · apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : s ≤ dist y x := (show s ≤ r from hs).trans hd
        simp [S, Metric.mem_ball, hy, not_lt.mpr hd, not_lt.mpr hs']
      · apply tendsto_const_nhds.congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge hd))]
          with s hs
        simp [S, Metric.mem_ball, hy, lt_of_not_ge hd, show dist y x < s from hs]
    · simpa [S, hy] using
        (tendsto_const_nhds (x := (0 : ℝ)) (l := 𝓝[Iic r] r))

/-- The supremum over positive real radii equals the measurable rational
supremum, by convergence from below at each positive radius. -/
theorem measurable_indicator_maximalTruncation (μ : Measure X) [SFinite μ]
    (K : X → X → ℝ) (hK : Measurable (Function.uncurry K))
    (hi : ∀ x, Integrable (K x) μ) (F : Set X) (hF : MeasurableSet F) :
    Measurable (fun x =>
      ⨆ r : {r : ℝ // 0 < r}, ENNReal.ofReal |truncatedIndicator μ K F r.1 x|) := by
  have heq (x : X) :
      (⨆ r : {r : ℝ // 0 < r}, ENNReal.ofReal |truncatedIndicator μ K F r.1 x|) =
      ⨆ q : {q : ℚ // 0 < q}, ENNReal.ofReal |truncatedIndicator μ K F (q.1 : ℝ) x| := by
    apply le_antisymm
    · apply iSup_le
      intro r
      obtain ⟨q, _, hq, hlim⟩ := Real.exists_seq_rat_strictMono_tendsto r.1
      have ht : Tendsto (fun n => (q n : ℝ)) atTop (𝓝[Iic r.1] r.1) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall fun n => (hq n).le)
      have hc := (continuousWithinAt_truncatedIndicator μ K F hF x (hi x) r.1).tendsto.comp ht
      have hf := (ENNReal.continuous_ofReal.comp continuous_abs).continuousAt.tendsto.comp hc
      apply le_of_tendsto hf
      have hp : ∀ᶠ n in atTop, (0 : ℝ) < (q n : ℝ) :=
        hlim.eventually (Ioi_mem_nhds r.2)
      filter_upwards [hp] with n hn
      exact le_iSup (fun q : {q : ℚ // 0 < q} =>
        ENNReal.ofReal |truncatedIndicator μ K F (q.1 : ℝ) x|)
        ⟨q n, by exact_mod_cast hn⟩
    · exact iSup_le fun q => le_iSup (fun r : {r : ℝ // 0 < r} =>
        ENNReal.ofReal |truncatedIndicator μ K F r.1 x|)
        ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩
  simp_rw [heq]
  exact Measurable.iSup fun q =>
    (measurable_truncatedIndicator μ K hK F hF (q.1 : ℝ)).abs.ennreal_ofReal

end Truncation

/-- At a good scale the difference of the two truncated integrals is
controlled by the annular size estimate and the doubling shell sum. -/
theorem truncation_difference_of_growth {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (x : X) (F : Set X) (hF : MeasurableSet F) (K : X → ℝ)
    (hK : Integrable K μ) (d : ℕ) {G C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r) (hx : x ∈ μ.support)
    (hgrowth : ∀ s > 0, μ.real (ball x s) ≤ G * s^d)
    (hsize : ∀ y ≠ x, |K y| ≤ C / (dist y x)^d) :
    ∃ k : ℕ,
      μ.real (ball x (5^(k+1) * r)) ≤ (2 * 5^d) * μ.real (ball x (5^k * r)) ∧
      |(∫ y in F \ ball x r, K y ∂μ) -
        (∫ y in F \ ball x (5^(k+1) * r), K y ∂μ)| ≤ C * ((4 * 5^d) * G) := by
  have hm : 0 < μ.real (ball x r) :=
    ENNReal.toReal_pos (ne_of_gt ((Measure.mem_support_iff_forall x).1 hx _
      (ball_mem_nhds x hr))) (measure_ne_top μ _)
  obtain ⟨k, hk, hsum⟩ := ball_doubling_shell_sum μ x d hr hm hgrowth
  refine ⟨k, hk, ?_⟩
  let R (j : ℕ) : ℝ := 5^j * r
  let S (j : ℕ) : Set X := F \ ball x (R j)
  let T (j : ℕ) : ℝ := ∫ y in S j, K y ∂μ
  let b (j : ℕ) : ℝ := μ.real (ball x (R (j+1))) / (R j)^d
  have hR (j : ℕ) : 0 < R j := by dsimp [R]; positivity
  have hstep (j : ℕ) : |T j - T (j+1)| ≤ C * b j := by
    have hmono : R j ≤ R (j+1) := by
      have heq : R (j+1) = 5 * R j := by simp [R, pow_succ]; ring
      rw [heq]
      linarith [hR j]
    have hsub : S (j+1) ⊆ S j :=
      sdiff_subset_sdiff_right (ball_subset_ball hmono)
    have hS : MeasurableSet (S (j+1)) := hF.diff measurableSet_ball
    rw [show T j - T (j+1) = ∫ y in S j \ S (j+1), K y ∂μ from
      (setIntegral_sdiff hS hK.integrableOn hsub).symm]
    have hset : S j \ S (j+1) ⊆ ball x (R (j+1)) := by
      intro y hy
      by_contra hn
      exact hy.2 ⟨hy.1.1, hn⟩
    have hmass : μ.real (S j \ S (j+1)) ≤ μ.real (ball x (R (j+1))) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hset)
    have hb0 : 0 ≤ C / (R j)^d := by positivity
    calc
      _ ≤ (C / (R j)^d) * μ.real (S j \ S (j+1)) := by
        rw [← Real.norm_eq_abs]
        exact
          (norm_setIntegral_le_of_norm_le_const (C := C / (R j)^d) (measure_ne_top μ _).lt_top
            (fun y (hy : y ∈ S j \ S (j+1)) => by
              have hdist : R j ≤ dist y x := le_of_not_gt hy.1.2
              have hne : y ≠ x := by
                intro he
                subst y
                rw [dist_self] at hdist
                exact (hR j).not_ge hdist
              rw [Real.norm_eq_abs]
              exact (hsize y hne).trans (div_le_div_of_nonneg_left hC
                (pow_pos (hR j) _) (pow_le_pow_left₀ (hR j).le hdist _))))
      _ ≤ (C / (R j)^d) * μ.real (ball x (R (j+1))) :=
        mul_le_mul_of_nonneg_left hmass hb0
      _ = C * b j := by simp [b, div_eq_mul_inv]; ring
  have htel (j : ℕ) : |T 0 - T j| ≤ C * ∑ i ∈ Finset.range j, b i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, mul_add, show T 0 - T (j+1) =
        (T 0 - T j) + (T j - T (j+1)) by ring]
      exact (abs_add_le _ _).trans (add_le_add ih (hstep j))
  simpa only [T, S, R, pow_zero, one_mul] using
    (htel (k+1)).trans (mul_le_mul_of_nonneg_left hsum hC)

/-- Local pair testing at a good scale. -/
theorem good_scale_average {m M β J I : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hβ : 0 ≤ β) (hJ : 0 ≤ J)
    (hd : M ≤ β * m) (hp : |I| ≤ J * Real.sqrt m * Real.sqrt M) :
    |I| / m ≤ J * Real.sqrt β := by
  have h := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_mul hβ] at h
  apply (div_le_iff₀ hm).2
  calc
    |I| ≤ J * Real.sqrt m * Real.sqrt M := hp
    _ ≤ J * Real.sqrt m * (Real.sqrt β * Real.sqrt m) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = J * Real.sqrt β * m := by
      calc
        _ = J * Real.sqrt β * (Real.sqrt m * Real.sqrt m) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hm.le]

/-- Cotlar arithmetic: combine the annular, far-field and local errors.
The analytic identities producing these quantities remain explicit inputs. -/
theorem cotlar_from_averages {tr far avg loc maxF err1 err2 β J : ℝ}
    (h1 : |tr - far| ≤ err1) (h2 : |far - (avg - loc)| ≤ err2)
    (havg : |avg| ≤ β * maxF) (hloc : |loc| ≤ J * Real.sqrt β) :
    |tr| ≤ err1 + err2 + β * maxF + J * Real.sqrt β := by
  have he : tr = (tr - far) + (far - (avg - loc)) + (avg - loc) := by ring
  calc
    |tr| = |(tr - far) + (far - (avg - loc)) + (avg - loc)| := congrArg abs he
    _ ≤ |(tr - far) + (far - (avg - loc))| + |avg - loc| := abs_add_le _ _
    _ ≤ (|tr - far| + |far - (avg - loc)|) + (|avg| + |loc|) :=
      add_le_add (abs_add_le _ _) (by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le avg (-loc))
    _ ≤ _ := by linarith

end Mazya60.Direct
#print axioms Mazya60.Direct.doubling_index
#print axioms Mazya60.Direct.first_doubling_index
#print axioms Mazya60.Direct.pre_doubling_sum
#print axioms Mazya60.Direct.doubling_shell_sum
#print axioms Mazya60.Direct.good_scale_average
#print axioms Mazya60.Direct.cotlar_from_averages
#print axioms Mazya60.Direct.ball_doubling_shell_sum
#print axioms Mazya60.Direct.truncation_difference_of_growth
#print axioms Mazya60.Direct.measurable_truncatedIndicator
#print axioms Mazya60.Direct.measurable_indicator_maximalTruncation
