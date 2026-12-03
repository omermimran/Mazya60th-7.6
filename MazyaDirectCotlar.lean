import Mathlib
import MazyaDirectMaximal
import MazyaTail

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

open MeasureTheory.Measure in
/-- A bounded density and a subcritical size singularity give absolute
row integrability and a uniform preliminary bound. -/
theorem bounded_density_kernel_rows {N d : ℕ} (hd : d < N)
    (μ : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure μ]
    (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hμ : μ ≤ ENNReal.ofReal B • volume)
    (K : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hsize : ∀ x y, |K x y| ≤ C / (dist y x)^d) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ x, Integrable (K x) μ ∧
      (∫ y, |K x y| ∂μ) ≤ B₀ := by
  let V := EuclideanSpace ℝ (Fin N)
  let _ : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by simpa [V] using Nat.zero_lt_of_lt hd)
  let f (z : V) := C / ‖z‖^d
  have h0 : IntegrableOn f (ball (0 : V) 1) volume := by
    apply (integrableOn_fun_norm_addHaar (volume : Measure V) (f := fun t : ℝ => C / t^d) (r := 1)).mpr
    have hN : d ≤ N-1 := by omega
    have hi : IntegrableOn (fun t : ℝ => C * t^(N-1-d)) (Ioo 0 1) volume :=
      ((continuous_const.mul (continuous_id.pow _)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    refine hi.congr_fun ?_ measurableSet_Ioo
    intro t ht
    change C * t^(N-1-d) = t^(Module.finrank ℝ V - 1) * (C / t^d)
    rw [show Module.finrank ℝ V = N by simp [V]]
    have he : N-1 = N-1-d+d := by omega
    conv_rhs => rw [he, pow_add]
    field_simp [ne_of_gt ht.1]
    <;> ring
  let L := ∫ z in ball (0 : V) 1, f z
  have hL : 0 ≤ L := integral_nonneg (fun z => div_nonneg hC (by positivity))
  refine ⟨B * L + C * μ.real univ, by positivity, fun x => ?_⟩
  let e : MeasurableEquiv V V := (Homeomorph.addRight (-x)).toMeasurableEquiv
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume (-x)
  have hball : e ⁻¹' ball (0 : V) 1 = ball x 1 := by
    ext y
    change y + -x ∈ ball (0 : V) 1 ↔ y ∈ ball x 1
    simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
  have hf (y : V) : f (e y) = C / (dist y x)^d := by
    change C / ‖y + -x‖^d = _
    rw [dist_eq_norm, sub_eq_add_neg]
  have hnear : IntegrableOn (f ∘ e) (ball x 1) volume := by
    rw [← hball]
    exact (he.integrableOn_comp_preimage e.measurableEmbedding).mpr h0
  have hscale : IntegrableOn (f ∘ e) (ball x 1) (ENNReal.ofReal B • volume) := by
    unfold IntegrableOn
    rw [Measure.restrict_smul]
    exact hnear.smul_measure ENNReal.ofReal_ne_top
  have hν : μ.restrict (ball x 1) ≤ (ENNReal.ofReal B • volume).restrict (ball x 1) :=
    Measure.restrict_mono Subset.rfl hμ
  have hm : AEStronglyMeasurable (K x) μ :=
    (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hn : IntegrableOn (K x) (ball x 1) μ := by
    apply (hscale.mono_measure hμ).mono' (hm.mono_measure Measure.restrict_le_self)
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, Function.comp_apply, hf]
      exact hsize x y
  have hfar (y : V) (hy : y ∈ (ball x 1)ᶜ) : |K x y| ≤ C := by
    have h : 1 ≤ dist y x := le_of_not_gt hy
    exact (hsize x y).trans ((div_le_iff₀ (by positivity)).2
      (by simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h d) hC))
  have hfi : IntegrableOn (K x) (ball x 1)ᶜ μ := by
    refine (integrable_const C).mono' (hm.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    rw [Real.norm_eq_abs]
    exact hfar y hy
  have hxi : Integrable (K x) μ :=
    integrableOn_univ.mp (union_compl_self (ball x 1) ▸ hn.union hfi)
  refine ⟨hxi, ?_⟩
  have hne : (∫ y in ball x 1, |K x y| ∂μ) ≤ B * L := by
    calc
      _ ≤ ∫ y in ball x 1, (f ∘ e) y ∂μ :=
        integral_mono hn.abs (hscale.mono_measure hμ)
          (fun y => by rw [Function.comp_apply, hf]; exact hsize x y)
      _ ≤ ∫ y in ball x 1, (f ∘ e) y ∂(ENNReal.ofReal B • volume) :=
        integral_mono_measure hν (Eventually.of_forall fun y => by
          rw [Function.comp_apply, hf]; positivity) hscale
      _ = _ := by
        rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hB, smul_eq_mul]
        congr 1
        rw [← hball]
        exact he.setIntegral_preimage_emb e.measurableEmbedding f _
  have hfa : (∫ y in (ball x 1)ᶜ, |K x y| ∂μ) ≤ C * μ.real univ := by
    have h := setIntegral_mono_on hfi.abs (integrable_const C) measurableSet_ball.compl hfar
    rw [setIntegral_const, smul_eq_mul] at h
    exact h.trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _))) hC)
  rw [← integral_add_compl measurableSet_ball hxi.abs]
  exact add_le_add hne hfa

section IndicatorCotlar

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Integrating an indicator against a kernel slice. -/
def indicatorIntegral (μ : Measure X) (K : X → X → ℝ) (F : Set X) (x : X) : ℝ :=
  ∫ y in F, K x y ∂μ

/-- Uniform row integrability supplies Fubini on every pair of restricted sets. -/
theorem kernel_restricted_prod_integrable (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ) (hK : Measurable (Function.uncurry K))
    (hrow : ∀ x, Integrable (K x) μ)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x, (∫ y, |K x y| ∂μ) ≤ B)
    (E F : Set X) : Integrable (Function.uncurry K) ((μ.restrict E).prod (μ.restrict F)) := by
  apply (integrable_prod_iff hK.aestronglyMeasurable).2
  refine ⟨Eventually.of_forall fun x => (hrow x).integrableOn, ?_⟩
  have hm := hK.norm.stronglyMeasurable.integral_prod_right' (ν := μ.restrict F)
  refine (integrable_const B).mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Real.norm_eq_abs, Function.uncurry_apply_pair]
  exact (setIntegral_le_integral (hrow x).abs
      (Eventually.of_forall fun _ => abs_nonneg _)).trans (hbound x)

/-- Symmetry turns the restricted Fubini identity into symmetry of indicator pairings. -/
theorem indicator_pair_swap (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ) (hK : Measurable (Function.uncurry K))
    (hrow : ∀ x, Integrable (K x) μ)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x, (∫ y, |K x y| ∂μ) ≤ B)
    (hsym : ∀ x y, K x y = K y x) (E F : Set X) :
    (∫ x in E, indicatorIntegral μ K F x ∂μ) =
      ∫ y in F, indicatorIntegral μ K E y ∂μ := by
  unfold indicatorIntegral
  rw [integral_integral_swap (kernel_restricted_prod_integrable μ K hK hrow hB hbound E F)]
  congr with y
  congr with x
  exact hsym x y

/-- Positivity of the actual kernel form implies the restricted pair estimate
by testing a linear combination of two indicators. -/
theorem indicator_pair_of_positive (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ) (hK : Measurable (Function.uncurry K))
    (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ x, Integrable (K x) μ)
    {B J : ℝ} (hB : 0 ≤ B) (hJ : 0 ≤ J) (hbound : ∀ x, (∫ y, |K x y| ∂μ) ≤ B)
    (hpos : ∀ f : X → ℝ, Measurable f → (∃ b : ℝ, ∀ x, |f x| ≤ b) →
      0 ≤ ∫ x, f x * (∫ y, K x y * f y ∂μ) ∂μ)
    (hdiag : ∀ S : Set X, MeasurableSet S →
      (∫ x in S, indicatorIntegral μ K S x ∂μ) ≤ J * μ.real S)
    (E F : Set X) (hE : MeasurableSet E) (hF : MeasurableSet F) :
    |∫ x in E, indicatorIntegral μ K F x ∂μ| ≤
      J * Real.sqrt (μ.real E) * Real.sqrt (μ.real F) := by
  classical
  let U := indicatorIntegral μ K E
  let V := indicatorIntegral μ K F
  let a := ∫ x in E, U x ∂μ
  let b := ∫ x in E, V x ∂μ
  let c := ∫ x in F, V x ∂μ
  have hT (S : Set X) (hS : MeasurableSet S) : Integrable (indicatorIntegral μ K S) μ := by
    have he : truncatedIndicator μ K S 0 = indicatorIntegral μ K S := by
      funext x
      simp [truncatedIndicator, indicatorIntegral]
    have hm := he ▸ measurable_truncatedIndicator μ K hK S hS 0
    refine (integrable_const B).mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_integral_le_integral_abs.trans ((setIntegral_le_integral (hrow x).abs
      (Eventually.of_forall fun _ => abs_nonneg _)).trans (hbound x))
  have hs : (∫ x in F, U x ∂μ) = b :=
    indicator_pair_swap μ K hK hrow hB hbound hsym F E
  have hpoly (t : ℝ) : 0 ≤ a * (t*t) + (2*b) * t + c := by
    let e := E.indicator (fun _ : X => (1 : ℝ))
    let f := F.indicator (fun _ : X => (1 : ℝ))
    let g (x : X) := t * e x + f x
    have hgm : Measurable g := (measurable_const.mul (measurable_const.indicator hE)).add
      (measurable_const.indicator hF)
    have hgb : ∀ x, |g x| ≤ |t| + 1 := by
      intro x
      by_cases he : x ∈ E <;> by_cases hf : x ∈ F <;>
        simp [g, e, f, he, hf, abs_add_le, abs_nonneg] <;> first | simpa using abs_add_le t (1 : ℝ) | positivity
    have hg (x : X) : (∫ y, K x y * g y ∂μ) = t * U x + V x := by
      have heq : (fun y => K x y * g y) =
          fun y => t * E.indicator (K x) y + F.indicator (K x) y := by
        funext y
        by_cases he : y ∈ E <;> by_cases hf : y ∈ F <;> simp [g, e, f, he, hf, mul_comm, mul_add]
      rw [heq, integral_add ((hrow x).indicator hE |>.const_mul t) ((hrow x).indicator hF),
        integral_const_mul, integral_indicator hE, integral_indicator hF]
      rfl
    let W (x : X) := t * U x + V x
    have hW : Integrable W μ := ((hT E hE).const_mul t).add (hT F hF)
    have heq : (fun x => g x * W x) =
        fun x => t * E.indicator W x + F.indicator W x := by
      funext x
      by_cases he : x ∈ E <;> by_cases hf : x ∈ F <;> simp [g, e, f, he, hf, add_mul]
    have hp := hpos g hgm ⟨|t|+1, hgb⟩
    simp_rw [hg] at hp
    change 0 ≤ ∫ x, g x * W x ∂μ at hp
    rw [heq, integral_add ((hW.indicator hE).const_mul t) (hW.indicator hF),
      integral_const_mul, integral_indicator hE, integral_indicator hF] at hp
    have hpE : (∫ x in E, W x ∂μ) = t*a + b := by
      dsimp [W, a, b]
      rw [integral_add ((hT E hE).const_mul t).integrableOn (hT F hF).integrableOn,
        integral_const_mul]
    have hpF : (∫ x in F, W x ∂μ) = t*b + c := by
      dsimp [W, c]
      rw [integral_add ((hT E hE).const_mul t).integrableOn (hT F hF).integrableOn,
        integral_const_mul, hs]
    rw [hpE, hpF] at hp
    linarith
  have ha : 0 ≤ a := by
    by_contra! hn
    let t := Real.sqrt ((c + 1) / (-a))
    have hc : 0 ≤ c := by simpa using hpoly 0
    have ht : t^2 = (c + 1) / (-a) := Real.sq_sqrt (div_nonneg (by linarith) (neg_nonneg.mpr hn.le))
    have ht' : (-a) * t^2 = c + 1 := by rw [ht]; field_simp [ne_of_lt hn]
    nlinarith only [hpoly t, hpoly (-t), ht']
  have hc : 0 ≤ c := by simpa using hpoly 0
  have hd := discrim_le_zero hpoly
  unfold discrim at hd
  have hab : b^2 ≤ a*c := by nlinarith
  have hsq : b^2 ≤ (J * μ.real E) * (J * μ.real F) :=
    hab.trans (mul_le_mul (hdiag E hE) (hdiag F hF) hc (by positivity))
  change |b| ≤ _
  calc
    |b| ≤ Real.sqrt ((J * μ.real E) * (J * μ.real F)) := by
      simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
    _ = _ := by
      have hnonneg : 0 ≤ J * μ.real E := mul_nonneg hJ ENNReal.toReal_nonneg
      rw [Real.sqrt_mul hnonneg, Real.sqrt_mul hJ, Real.sqrt_mul hJ]
      calc
        _ = (Real.sqrt J * Real.sqrt J) * Real.sqrt (μ.real E) *
            Real.sqrt (μ.real F) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hJ]

/-- Pointwise Cotlar inequality under the analytic slice and pair estimates.
The geometric comparisons, good-scale selection and averaging are derived here. -/
theorem cotlar_indicator {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ) (d : ℕ) {G C J : ℝ} (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hrow : ∀ z, Integrable (K z) μ)
    (hT : ∀ S : Set X, MeasurableSet S → Integrable (indicatorIntegral μ K S) μ)
    (hpair : ∀ E F : Set X, MeasurableSet E → MeasurableSet F →
      |∫ z in E, indicatorIntegral μ K F z ∂μ| ≤ J * Real.sqrt (μ.real E) *
        Real.sqrt (μ.real F))
    (x : X) (hx : x ∈ μ.support)
    (hgrowth : ∀ s > 0, μ.real (ball x s) ≤ G * s^d)
    (hsize : ∀ y ≠ x, |K x y| ≤ C / (dist y x)^d)
    (hreg : ∀ z y, y ≠ x → dist x z ≤ dist x y / 2 →
      |K x y - K z y| ≤ C * dist x z / (dist x y)^(d+1))
    (F : Set X) (hF : MeasurableSet F) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal |truncatedIndicator μ K F r x| ≤
      ENNReal.ofReal (C * ((4 * 5^d) * G) + 2 * C * G * (2 : ℝ)^d +
        J * Real.sqrt (2 * 5^d)) +
      ENNReal.ofReal (2 * 5^d) *
        modifiedMaximal μ (μ.withDensity (fun z => ENNReal.ofReal |indicatorIntegral μ K F z|)) x := by
  let β : ℝ := 2 * 5^d
  let κ := μ.withDensity (fun z => ENNReal.ofReal |indicatorIntegral μ K F z|)
  let M := modifiedMaximal μ κ x
  have hβ : 0 < β := by dsimp [β]; positivity
  by_cases hM : M = ⊤
  · change _ ≤ ENNReal.ofReal _ + ENNReal.ofReal β * M
    simp [hM, ENNReal.mul_top, (ENNReal.ofReal_pos.mpr hβ).ne']
  obtain ⟨j, hj, hnear⟩ := truncation_difference_of_growth μ x F hF (K x)
    (hrow x) d hC hr hx hgrowth hsize
  let R : ℝ := 5^j * r
  let B := ball x R
  let L := F ∩ ball x (5*R)
  let U := F \ ball x (5*R)
  let m := μ.real B
  have hR : 0 < R := by dsimp [R]; positivity
  have hR' : (5 : ℝ)^(j+1) * r = 5*R := by simp [R, pow_succ]; ring
  rw [hR'] at hj hnear
  have hB : MeasurableSet B := measurableSet_ball
  have hL : MeasurableSet L := hF.inter measurableSet_ball
  have hU : MeasurableSet U := hF.diff measurableSet_ball
  have hmE : 0 < μ B := (Measure.mem_support_iff_forall x).1 hx _ (ball_mem_nhds x hR)
  have hm : 0 < m := ENNReal.toReal_pos hmE.ne' (measure_ne_top μ _)
  have hp : |∫ z in B, indicatorIntegral μ K L z ∂μ| / m ≤ J * Real.sqrt β := by
    apply good_scale_average hm ENNReal.toReal_nonneg hβ.le hJ hj
    exact (hpair B L hB hL).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono inter_subset_right))) (by positivity))
  have hsplit (z : X) : indicatorIntegral μ K L z + indicatorIntegral μ K U z =
      indicatorIntegral μ K F z :=
    integral_inter_add_sdiff measurableSet_ball (hrow z).integrableOn
  have hsum : (∫ z in B, indicatorIntegral μ K F z ∂μ) -
      (∫ z in B, indicatorIntegral μ K L z ∂μ) =
        ∫ z in B, indicatorIntegral μ K U z ∂μ := by
    have he := integral_add (hT L hL).integrableOn (hT U hU).integrableOn
      (μ := μ.restrict B)
    simp_rw [hsplit] at he
    linarith
  let far := indicatorIntegral μ K U x
  let err : ℝ := 2*C*G*(2:ℝ)^d
  have hfar : |far - ((∫ z in B, indicatorIntegral μ K U z ∂μ) / m)| ≤ err := by
    have hi := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := B)
      (f := fun z => far - indicatorIntegral μ K U z) (C := err) (measure_lt_top μ B)
      (fun z hz => by
        rw [Real.norm_eq_abs]
        have hd : dist z x < R := hz
        rw [dist_comm] at hd
        exact Mazya60.Tail.far_indicator_oscillation μ K x z F d
          (by positivity : 0 < 5*R) hC (by linarith) (hrow x) (hrow z) hgrowth (hreg z))
    rw [Real.norm_eq_abs, integral_sub (integrable_const _) (hT U hU).integrableOn,
      setIntegral_const, smul_eq_mul] at hi
    -- Multiply the centered average by the positive mass before taking its absolute value.
    have he : (far - (∫ z in B, indicatorIntegral μ K U z ∂μ) / m) * m =
        m * far - (∫ z in B, indicatorIntegral μ K U z ∂μ) := by
      field_simp
    have hh := hi
    rw [← he, abs_mul, abs_of_pos hm] at hh
    exact (mul_le_mul_iff_left₀ hm).mp hh
  have havg : |∫ z in B, indicatorIntegral μ K F z ∂μ| / m ≤ β * M.toReal := by
    let I := ∫ z in B, |indicatorIntegral μ K F z| ∂μ
    have hκ : κ B = ENNReal.ofReal I := by
      rw [withDensity_apply _ hB, ← ofReal_integral_eq_lintegral_ofReal (hT F hF).abs.integrableOn
        (Eventually.of_forall fun z => abs_nonneg (indicatorIntegral μ K F z))]
    have hI : 0 ≤ I := integral_nonneg (fun z => abs_nonneg (indicatorIntegral μ K F z))
    have hMf := ball_ratio_le_modifiedMaximal μ κ (withDensity_absolutelyContinuous _ _) x hR
    change κ B / μ (ball x (5*R)) ≤ M at hMf
    have hreal := ENNReal.toReal_mono hM hMf
    rw [hκ, ENNReal.toReal_div, ENNReal.toReal_ofReal hI] at hreal
    have hlarge : 0 < μ.real (ball x (5*R)) := ENNReal.toReal_pos
      (ne_of_gt (hmE.trans_le (measure_mono (ball_subset_ball (by linarith)))))
      (measure_ne_top μ _)
    have hIb := (div_le_iff₀ hlarge).1 hreal
    apply (div_le_iff₀ hm).2
    calc
      _ ≤ I := abs_integral_le_integral_abs
      _ ≤ M.toReal * μ.real (ball x (5*R)) := hIb
      _ ≤ M.toReal * (β * m) := mul_le_mul_of_nonneg_left hj ENNReal.toReal_nonneg
      _ = _ := by ring
  have htotal := cotlar_from_averages hnear
    (show |far - ((∫ z in B, indicatorIntegral μ K F z ∂μ) / m -
        (∫ z in B, indicatorIntegral μ K L z ∂μ) / m)| ≤ err by
      rw [← sub_div, hsum]
      exact hfar)
    (by rw [abs_div, abs_of_pos hm]; exact havg)
    (by rw [abs_div, abs_of_pos hm]; exact hp)
  have hG : 0 ≤ G := by
    have h := hgrowth 1 (by norm_num)
    simp only [one_pow, mul_one] at h
    exact ENNReal.toReal_nonneg.trans h
  change ENNReal.ofReal _ ≤ ENNReal.ofReal _ + ENNReal.ofReal β * M
  rw [← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul hβ.le,
    ← ENNReal.ofReal_add (by positivity : 0 ≤ C * ((4 * 5^d) * G) + err + J * Real.sqrt β)
      (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by simpa [truncatedIndicator, far, indicatorIntegral, U, err, add_assoc, add_comm, add_left_comm]
    using htotal)

/-- Integrated Cotlar control with constants independent of the preliminary
absolute row bound. The latter supplies integrability of the averages. -/
theorem cotlar_indicator_integral (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ) (hK : Measurable (Function.uncurry K))
    (d : ℕ) {G C J B₀ : ℝ} (hG : 0 ≤ G) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hB₀ : 0 ≤ B₀) (hrow : ∀ z, Integrable (K z) μ)
    (hbound : ∀ z, (∫ y, |K z y| ∂μ) ≤ B₀)
    (hpair : ∀ E F : Set X, MeasurableSet E → MeasurableSet F →
      |∫ z in E, indicatorIntegral μ K F z ∂μ| ≤ J * Real.sqrt (μ.real E) *
        Real.sqrt (μ.real F))
    (hgrowth : ∀ x s, 0 < s → μ.real (ball x s) ≤ G * s^d)
    (hsize : ∀ x y, y ≠ x → |K x y| ≤ C / (dist y x)^d)
    (hreg : ∀ x z y, y ≠ x → dist x z ≤ dist x y / 2 →
      |K x y - K z y| ≤ C * dist x z / (dist x y)^(d+1))
    (E F : Set X) (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (∫ x in E, (⨆ r : {r : ℝ // 0 < r},
      ENNReal.ofReal |truncatedIndicator μ K F r.1 x|).toReal ∂μ) ≤
      (C * ((4 * 5^d) * G) + 2 * C * G * (2 : ℝ)^d + J * Real.sqrt (2 * 5^d)) * μ.real E +
      (2 * 5^d) * (8 * (2 * (J * Real.sqrt (μ.real F))) * Real.sqrt (μ.real E)) := by
  let β : ℝ := 2 * 5^d
  let D : ℝ := C * ((4 * 5^d) * G) + 2 * C * G * (2 : ℝ)^d + J * Real.sqrt β
  let M := modifiedMaximal μ (μ.withDensity (fun y => ENNReal.ofReal |indicatorIntegral μ K F y|))
  let T (x : X) := ⨆ r : {r : ℝ // 0 < r}, ENNReal.ofReal |truncatedIndicator μ K F r.1 x|
  have ht (x : X) (S : Set X) : |indicatorIntegral μ K S x| ≤ B₀ :=
    abs_integral_le_integral_abs.trans ((setIntegral_le_integral (hrow x).abs
      (Eventually.of_forall fun y => abs_nonneg (K x y))).trans (hbound x))
  have hm (S : Set X) (hS : MeasurableSet S) : Measurable (indicatorIntegral μ K S) := by
    have he : truncatedIndicator μ K S 0 = indicatorIntegral μ K S := by
      funext x
      simp [truncatedIndicator, indicatorIntegral]
    exact he ▸ measurable_truncatedIndicator μ K hK S hS 0
  have hi (S : Set X) (hS : MeasurableSet S) : Integrable (indicatorIntegral μ K S) μ :=
    (integrable_const B₀).mono' (hm S hS).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact ht x S)
  have hκ : μ.withDensity (fun y => ENNReal.ofReal |indicatorIntegral μ K F y|) ≤
      ENNReal.ofReal B₀ • μ := by
    rw [← withDensity_const]
    exact withDensity_mono (Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (ht x F))
  let κ := μ.withDensity (fun y => ENNReal.ofReal |indicatorIntegral μ K F y|)
  let _ : IsFiniteMeasure κ := ⟨(hκ univ).trans_lt (ENNReal.mul_lt_top
    ENNReal.ofReal_ne_top.lt_top (measure_lt_top μ _))⟩
  have hM (x : X) : M x ≤ ENNReal.ofReal B₀ :=
    modifiedMaximal_le_of_le_smul μ _ hκ x
  have hTm (x : X) : T x ≤ ENNReal.ofReal B₀ :=
    iSup_le fun r => ENNReal.ofReal_le_ofReal (ht x (F \ ball x r.1))
  have hTi : Integrable (fun x => (T x).toReal) μ :=
    (integrable_const B₀).mono'
      (measurable_indicator_maximalTruncation μ K hK hrow F hF).ennreal_toReal.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_ofReal hB₀]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hTm x))
  have hMi : Integrable (fun x => (M x).toReal) μ :=
    (integrable_const B₀).mono' (measurable_modifiedMaximal μ κ).ennreal_toReal.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_ofReal hB₀]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM x))
  have htest : ∀ S : Set X, MeasurableSet S →
      (∫ x in S, |indicatorIntegral μ K F x| ∂μ) ≤
        (2 * (J * Real.sqrt (μ.real F))) * Real.sqrt (μ.real S) := by
    apply restricted_abs μ _ (hm F hF) (hi F hF) (by positivity)
    intro S hS
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hpair S F hS hF
  have hML := modifiedMaximal_restricted_L1 μ _ (hm F hF) (by positivity) hB₀
    (fun x => ht x F) htest E hE
  have ha : ∀ᵐ x ∂μ, (T x).toReal ≤ D + β * (M x).toReal := by
    filter_upwards [μ.support_mem_ae] with x hx
    have h := iSup_le (fun r : {r : ℝ // 0 < r} =>
      cotlar_indicator μ K d hC hJ hrow hi hpair x hx (hgrowth x) (hsize x) (hreg x) F hF r.2)
    change T x ≤ ENNReal.ofReal D + ENNReal.ofReal β * M x at h
    have hMt := ne_of_lt ((hM x).trans_lt ENNReal.ofReal_ne_top.lt_top)
    rw [← ENNReal.ofReal_toReal hMt, ← ENNReal.ofReal_mul (by positivity : 0 ≤ β),
      ← ENNReal.ofReal_add (by positivity : 0 ≤ D) (by positivity)] at h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hU : Integrable (fun x => D + β * (M x).toReal) μ :=
    (integrable_const D).add (hMi.const_mul β)
  have hb : (∫ x in E, (T x).toReal ∂μ) ≤ (∫ x in E, D + β * (M x).toReal ∂μ) :=
    integral_mono_ae hTi.integrableOn hU.integrableOn (ae_mono Measure.restrict_le_self ha)
  rw [integral_add (integrable_const _) (hMi.const_mul β).integrableOn,
    setIntegral_const, smul_eq_mul, integral_const_mul] at hb
  exact hb.trans (by
    rw [mul_comm (μ.real E) D]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hML (by positivity)))

/-- The integrated Cotlar bound for bounded Euclidean densities, using
only the kernel assumptions and the diagonal tests of Section 3. -/
theorem cotlar_bounded_density {N d : ℕ} (hd : d < N)
    (μ : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure μ]
    (K : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (hK : Measurable (Function.uncurry K))
    {G C J B : ℝ} (hG : 0 ≤ G) (hC : 0 ≤ C) (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hμ : μ ≤ ENNReal.ofReal B • volume)
    (hsym : ∀ x y, K x y = K y x) (hzero : ∀ x, K x x = 0)
    (hgrowth : ∀ x s, 0 < s → μ.real (ball x s) ≤ G * s^d)
    (hsize : ∀ x y, y ≠ x → |K x y| ≤ C / (dist y x)^d)
    (hreg : ∀ x z y, y ≠ x → dist x z ≤ dist x y / 2 →
      |K x y - K z y| ≤ C * dist x z / (dist x y)^(d+1))
    (hpos : ∀ f : EuclideanSpace ℝ (Fin N) → ℝ,
      Measurable f → (∃ b : ℝ, ∀ x, |f x| ≤ b) →
      0 ≤ ∫ x, f x * (∫ y, K x y * f y ∂μ) ∂μ)
    (hdiag : ∀ S, MeasurableSet S →
      (∫ x in S, indicatorIntegral μ K S x ∂μ) ≤ J * μ.real S)
    (E F : Set (EuclideanSpace ℝ (Fin N))) (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (∫ x in E, (⨆ r : {r : ℝ // 0 < r},
      ENNReal.ofReal |truncatedIndicator μ K F r.val x|).toReal ∂μ) ≤
      (C * ((4 * 5^d) * G) + 2 * C * G * (2 : ℝ)^d + J * Real.sqrt (2 * 5^d)) * μ.real E +
      (2 * 5^d) * (8 * (2 * (J * Real.sqrt (μ.real F))) * Real.sqrt (μ.real E)) := by
  have hsz (x y : EuclideanSpace ℝ (Fin N)) : |K x y| ≤ C / (dist y x)^d := by
    by_cases h : y = x
    · subst y
      rw [hzero, abs_zero]
      positivity
    · exact hsize x y h
  obtain ⟨B₀, hB₀, hrows⟩ := bounded_density_kernel_rows hd μ B C hB hC hμ K hK hsz
  have hrow (x) := (hrows x).1
  have hbound (x) := (hrows x).2
  exact cotlar_indicator_integral μ K hK d hG hC hJ hB₀ hrow hbound
    (indicator_pair_of_positive μ K hK hsym hrow hB₀ hJ hbound hpos hdiag)
    hgrowth hsize hreg E F hE hF

end IndicatorCotlar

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
#print axioms Mazya60.Direct.cotlar_indicator
#print axioms Mazya60.Direct.cotlar_indicator_integral
#print axioms Mazya60.Direct.bounded_density_kernel_rows
#print axioms Mazya60.Direct.indicator_pair_swap
#print axioms Mazya60.Direct.indicator_pair_of_positive
#print axioms Mazya60.Direct.cotlar_bounded_density
