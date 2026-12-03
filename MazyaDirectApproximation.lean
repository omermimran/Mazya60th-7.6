
import Mathlib
import MazyaDirectAtomic

open Set Metric MeasureTheory Filter
open scoped ENNReal BigOperators Topology

noncomputable section

namespace Mazya60.Direct

/-- The radial singularity is locally integrable
    when its exponent is strictly below the dimension. -/
theorem approximation_radial_integrable
    {N d : ℕ} (hd : d < N) (C : ℝ) :
    IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin N) =>
        C / ‖z‖^d)
      (ball 0 1) volume := by
  let V := EuclideanSpace ℝ (Fin N)
  let _ : Nontrivial V :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (by simpa [V] using Nat.zero_lt_of_lt hd)
  change IntegrableOn
    (fun z : V => C / ‖z‖^d)
    (ball (0 : V) 1) volume
  apply
    (integrableOn_fun_norm_addHaar
      (volume : Measure V)
      (f := fun t : ℝ => C / t^d)
      (r := 1)).mpr
  have hN : d ≤ N - 1 := by omega
  have hi :
      IntegrableOn
        (fun t : ℝ => C * t^(N-1-d))
        (Ioo 0 1) volume :=
    ((continuous_const.mul
      (continuous_id.pow _)).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
  refine hi.congr_fun ?_ measurableSet_Ioo
  intro t ht
  change C * t^(N-1-d) =
    t^(Module.finrank ℝ V - 1) * (C / t^d)
  rw [show Module.finrank ℝ V = N by simp [V]]
  have he : N-1 = N-1-d+d := by omega
  conv_rhs => rw [he, pow_add]
  field_simp [ne_of_gt ht.1]
  <;> ring


/-- A translated radial majorant bounds the kernel
    integral on any sufficiently small ball. -/
theorem approximation_near_bound
    {N d : ℕ} (hd : d < N)
    (μ : Measure (EuclideanSpace ℝ (Fin N)))
    [IsFiniteMeasure μ]
    (K : EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin N) → ℝ)
    {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hμ : μ ≤ ENNReal.ofReal B • volume)
    (hrow : ∀ x, Integrable (K x) μ)
    (hsize : ∀ x y,
      |K x y| ≤ C / (dist y x)^d)
    (x : EuclideanSpace ℝ (Fin N))
    {r : ℝ} (hr : r ≤ 1) :
    (∫ y in ball x r, |K x y| ∂μ) ≤
      B * (∫ z in
        ball (0 : EuclideanSpace ℝ (Fin N)) r,
          C / ‖z‖^d ∂volume) := by
  let V := EuclideanSpace ℝ (Fin N)
  let f (z : V) := C / ‖z‖^d
  have h0 : IntegrableOn f (ball (0 : V) r) volume :=
    (approximation_radial_integrable hd C).mono_set
      (ball_subset_ball hr)
  let e : MeasurableEquiv V V :=
    (Homeomorph.addRight (-x)).toMeasurableEquiv
  have he : MeasurePreserving e volume volume :=
    measurePreserving_add_right volume (-x)
  have hball :
      e ⁻¹' ball (0 : V) r = ball x r := by
    ext y
    change y + -x ∈ ball (0 : V) r ↔
      y ∈ ball x r
    simp [Metric.mem_ball, dist_eq_norm,
      sub_eq_add_neg]
  have hf (y : V) :
      f (e y) = C / (dist y x)^d := by
    change C / ‖y + -x‖^d = _
    rw [dist_eq_norm, sub_eq_add_neg]
  have hnear :
      IntegrableOn (f ∘ e) (ball x r) volume := by
    rw [← hball]
    exact
      (he.integrableOn_comp_preimage
        e.measurableEmbedding).mpr h0
  have hscale :
      IntegrableOn (f ∘ e) (ball x r)
        (ENNReal.ofReal B • volume) := by
    unfold IntegrableOn
    rw [Measure.restrict_smul]
    exact hnear.smul_measure ENNReal.ofReal_ne_top
  have hν :
      μ.restrict (ball x r) ≤
        (ENNReal.ofReal B • volume).restrict
          (ball x r) :=
    Measure.restrict_mono Subset.rfl hμ
  calc
    _ ≤ ∫ y in ball x r, (f ∘ e) y ∂μ := by
      apply integral_mono
        (hrow x).abs.integrableOn
        (hscale.mono_measure hμ)
      intro y
      rw [Function.comp_apply, hf]
      exact hsize x y
    _ ≤ ∫ y in ball x r, (f ∘ e) y
          ∂(ENNReal.ofReal B • volume) := by
      apply integral_mono_measure hν
      · exact Eventually.of_forall fun y => by
          rw [Function.comp_apply, hf]
          positivity
      · exact hscale
    _ = _ := by
      rw [Measure.restrict_smul,
        integral_smul_measure,
        ENNReal.toReal_ofReal hB, smul_eq_mul]
      congr 1
      rw [← hball]
      exact he.setIntegral_preimage_emb
        e.measurableEmbedding f _


/-- The singular radial majorant has vanishing
    integral on balls whose radius tends to zero. -/
theorem approximation_radial_small
    {N d : ℕ}
    (hd₀ : 0 < d) (hd : d < N)
    (B C : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      B * (∫ z in
        ball (0 : EuclideanSpace ℝ (Fin N)) r,
          C / ‖z‖^d ∂volume) < ε := by
  let V := EuclideanSpace ℝ (Fin N)
  let f (z : V) := C / ‖z‖^d
  let g : V → ℝ :=
    (ball (0 : V) 1).indicator f
  have hf : Measurable f := by
    dsimp [f]
    fun_prop
  have hg : Integrable g volume := by
    dsimp [g, f]
    exact
      (integrable_indicator_iff measurableSet_ball).mpr
        (approximation_radial_integrable hd C)
  have hfzero : f 0 = 0 := by
    simp [f, Nat.ne_of_gt hd₀]
  have hlim :
      Tendsto
        (fun r : ℝ =>
          ∫ z, (ball (0 : V) r).indicator f z
            ∂volume)
        (𝓝 (0 : ℝ))
        (𝓝 (∫ z : V, (0 : ℝ) ∂volume)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z => ‖g z‖)
    · exact Eventually.of_forall fun r =>
        (hf.indicator
          measurableSet_ball).aestronglyMeasurable
    · filter_upwards
        [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)]
        with r hr
      exact ae_of_all _ fun z => by
        by_cases hz : z ∈ ball (0 : V) r
        · have hz₁ : z ∈ ball (0 : V) 1 :=
            ball_subset_ball hr.le hz
          simp [g, hz, hz₁]
        · simp [hz, g]
    · exact hg.norm
    · apply ae_of_all
      intro z
      by_cases hz : z = 0
      · subst z
        have heq : ∀ r : ℝ,
            (ball (0 : V) r).indicator f 0 = 0 := by
          intro r
          by_cases hmem : (0 : V) ∈ ball (0 : V) r
          · rw [Set.indicator_of_mem hmem, hfzero]
          · exact Set.indicator_of_notMem hmem _
        simp_rw [heq]
        exact tendsto_const_nhds
      · have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
        apply tendsto_const_nhds.congr'
        filter_upwards [Iio_mem_nhds hp] with r hr
        have hn : z ∉ ball (0 : V) r := by
          simp only [Metric.mem_ball,
            dist_zero_right, not_lt]
          exact hr.le
        simp [hn]
  have hscaled :
      Tendsto
        (fun r : ℝ =>
          B * (∫ z in ball (0 : V) r,
            f z ∂volume))
        (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simp_rw [← integral_indicator measurableSet_ball]
    have hconst :
        Tendsto (fun _ : ℝ => B)
          (𝓝 (0 : ℝ)) (𝓝 B) :=
      tendsto_const_nhds
    have hh := hconst.mul hlim
    simpa using hh
  have hmem :
      {r : ℝ |
        B * (∫ z in ball (0 : V) r,
          f z ∂volume) < ε} ∈ 𝓝 (0 : ℝ) :=
    hscaled.eventually (Iio_mem_nhds hε)
  obtain ⟨δ, hδ, hsub⟩ :=
    Metric.mem_nhds_iff.mp hmem
  let r : ℝ := min (δ / 2) 1
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min (by positivity) (by norm_num)
  have hr₁ : r ≤ 1 := min_le_right _ _
  have hrδ : r < δ :=
    (min_le_left (δ / 2) (1 : ℝ)).trans_lt
      (by linarith)
  have hrmem : r ∈ ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq,
      sub_zero, abs_of_pos hr]
    exact hrδ
  exact ⟨r, hr, hr₁, hsub hrmem⟩


/-- Uniform smallness of all kernel rows near
    their singularities. The density bound is used
    only for this approximation estimate. -/
theorem approximation_uniform_near
    {N d : ℕ}
    (hd₀ : 0 < d) (hd : d < N)
    (μ : Measure (EuclideanSpace ℝ (Fin N)))
    [IsFiniteMeasure μ]
    (K : EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin N) → ℝ)
    {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hμ : μ ≤ ENNReal.ofReal B • volume)
    (hrow : ∀ x, Integrable (K x) μ)
    (hsize : ∀ x y,
      |K x y| ≤ C / (dist y x)^d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x,
      (∫ y in ball x r, |K x y| ∂μ) < ε := by
  obtain ⟨r, hr, hr₁, hsmall⟩ :=
    approximation_radial_small hd₀ hd B C hε
  refine ⟨r, hr, fun x => ?_⟩
  exact
    (approximation_near_bound hd μ K
      hB hC hμ hrow hsize x hr₁).trans_lt hsmall


/-- Uniform L¹ continuity of the kernel columns.

    This is the main analytic estimate needed
    for the atomic approximation argument. -/
theorem approximation_kernel_L1_uniform
    {N d : ℕ}
    (hd₀ : 0 < d) (hd : d < N)
    (μ : Measure (EuclideanSpace ℝ (Fin N)))
    [IsFiniteMeasure μ]
    (K : EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin N) → ℝ)
    {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hμ : μ ≤ ENNReal.ofReal B • volume)
    (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ x, Integrable (K x) μ)
    (hsize : ∀ x y,
      |K x y| ≤ C / (dist y x)^d)
    (hreg : ∀ x z y, y ≠ x →
      dist x z ≤ dist x y / 2 →
      |K x y - K z y| ≤
        C * dist x z / (dist x y)^(d+1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y z, dist y z ≤ δ →
      (∫ x, |K x y - K x z| ∂μ) < ε := by
  let V := EuclideanSpace ℝ (Fin N)
  obtain ⟨R, hR, hsmall⟩ :=
    approximation_uniform_near hd₀ hd μ K
      hB hC hμ hrow hsize
      (show 0 < ε / 4 by positivity)
  let r : ℝ := R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : R = 2 * r := by dsimp [r]; ring
  let A : ℝ := C * μ.real univ / r^(d+1)
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  let δ : ℝ :=
    min (r / 2) (ε / (4 * (A + 1)))
  have hδ : 0 < δ := by
    dsimp [δ]
    apply lt_min <;> positivity
  have hδr : δ ≤ r / 2 := min_le_left _ _
  have hδA : δ * A ≤ ε / 4 := by
    have hh : δ ≤ ε / (4 * (A + 1)) :=
      min_le_right _ _
    have hh' :=
      (le_div_iff₀
        (show 0 < 4 * (A + 1) by positivity)).mp hh
    nlinarith
  refine ⟨δ, hδ, ?_⟩
  intro y z hyz
  let S : Set V := ball y r
  have hS : MeasurableSet S := measurableSet_ball

  have hcol (v : V) :
      Integrable (fun x => K x v) μ :=
    (hrow v).congr
      (Eventually.of_forall fun x => hsym v x)

  have hdiff :
      Integrable (fun x => K x y - K x z) μ :=
    (hcol y).sub (hcol z)

  have hsuby : S ⊆ ball y R :=
    ball_subset_ball (by linarith)

  have hsubz : S ⊆ ball z R := by
    intro x hx
    have hx' : dist x y < r := hx
    change dist x z < R
    linarith [dist_triangle x y z]

  have hsmallcol (v : V) :
      (∫ x in ball v R, |K x v| ∂μ) <
        ε / 4 := by
    calc
      _ = ∫ x in ball v R, |K v x| ∂μ :=
        integral_congr_ae
          (Eventually.of_forall fun x =>
            congrArg abs (hsym x v))
      _ < ε / 4 := hsmall v

  have hnearY :
      (∫ x in S, |K x y| ∂μ) < ε / 4 := by
    apply lt_of_le_of_lt _ (hsmallcol y)
    exact setIntegral_mono_set
      (hcol y).abs.integrableOn
      (Eventually.of_forall fun x =>
        abs_nonneg (K x y))
      (Eventually.of_forall fun _ hx => hsuby hx)

  have hnearZ :
      (∫ x in S, |K x z| ∂μ) < ε / 4 := by
    apply lt_of_le_of_lt _ (hsmallcol z)
    exact setIntegral_mono_set
      (hcol z).abs.integrableOn
      (Eventually.of_forall fun x =>
        abs_nonneg (K x z))
      (Eventually.of_forall fun _ hx => hsubz hx)

  have hnear :
      (∫ x in S, |K x y - K x z| ∂μ) <
        ε / 2 := by
    calc
      _ ≤ ∫ x in S, (|K x y| + |K x z|) ∂μ := by
        apply integral_mono hdiff.abs.integrableOn
          ((hcol y).abs.add (hcol z).abs).integrableOn
        intro x
        simpa [sub_eq_add_neg, abs_neg] using
          abs_add_le (K x y) (-K x z)
      _ = (∫ x in S, |K x y| ∂μ) +
            (∫ x in S, |K x z| ∂μ) :=
        integral_add
          (hcol y).abs.integrableOn
          (hcol z).abs.integrableOn
      _ < ε / 2 := by linarith

  have hfarpoint (x : V) (hx : x ∈ Sᶜ) :
      |K x y - K x z| ≤
        C * δ / r^(d+1) := by
    have hx' : r ≤ dist x y := le_of_not_gt hx
    have hxy : x ≠ y := by
      intro he
      subst x
      simp only [dist_self] at hx'
      linarith
    have hdxy : r ≤ dist y x := by
      simpa only [dist_comm y x] using hx'
    have hhalf : dist y z ≤ dist y x / 2 := by
      linarith
    rw [hsym x y, hsym x z]
    calc
      _ ≤ C * dist y z / (dist y x)^(d+1) :=
        hreg y z x hxy hhalf
      _ ≤ C * δ / (dist y x)^(d+1) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hyz hC)
          (by positivity)
      _ ≤ C * δ / r^(d+1) :=
        div_le_div_of_nonneg_left
          (mul_nonneg hC hδ.le)
          (pow_pos hr _)
          (pow_le_pow_left₀ hr.le hdxy _)

  have hfar :
      (∫ x in Sᶜ, |K x y - K x z| ∂μ) ≤
        ε / 4 := by
    calc
      _ ≤ (C * δ / r^(d+1)) * μ.real Sᶜ := by
        have hh := setIntegral_mono_on
          hdiff.abs.integrableOn
          (integrable_const (C * δ / r^(d+1)))
          hS.compl hfarpoint
        simpa only [setIntegral_const, smul_eq_mul,
          mul_comm] using hh
      _ ≤ (C * δ / r^(d+1)) * μ.real univ := by
        apply mul_le_mul_of_nonneg_left
        · exact ENNReal.toReal_mono
            (measure_ne_top μ _)
            (measure_mono (subset_univ _))
        · positivity
      _ = δ * A := by dsimp [A]; ring
      _ ≤ ε / 4 := hδA

  rw [← integral_add_compl hS hdiff.abs]
  linarith


section WeakTransfer

variable {X : Type*} [MeasurableSpace X]

/-- Uniform weak type estimates survive arbitrarily
    accurate L¹ approximation, with a factor of two.

    No convergence theorem for distribution functions
    is assumed: the proof uses Chebyshev directly. -/
theorem approximation_weak_one_transfer
    (μ : Measure X) [IsFiniteMeasure μ]
    (T : X → ℝ)
    (hTm : Measurable T)
    (hTi : Integrable T μ)
    {A m : ℝ}
    (happrox : ∀ ε > 0,
      ∃ U : X → ℝ,
        Measurable U ∧ Integrable U μ ∧
        (∫ x, |T x - U x| ∂μ) < ε ∧
        ∀ s > 0,
          μ.real {x | s < |U x|} ≤ A * m / s)
    {t : ℝ} (ht : 0 < t) :
    μ.real {x | t < |T x|} ≤
      2 * A * m / t := by
  by_contra! h
  let e : ℝ :=
    μ.real {x | t < |T x|} - 2 * A * m / t
  have he : 0 < e := sub_pos.mpr h
  have ht₂ : 0 < t / 2 := by positivity
  obtain ⟨U, hUm, hUi, herr, hweak⟩ :=
    happrox (e * (t / 2)) (mul_pos he ht₂)
  let P : Set X := {x | t / 2 < |U x|}
  let Q : Set X :=
    {x | t / 2 ≤ |T x - U x|}
  have hsub : {x | t < |T x|} ⊆ P ∪ Q := by
    intro x hx
    by_contra hn
    have hp : |U x| ≤ t / 2 :=
      le_of_not_gt (fun hh => hn (Or.inl hh))
    have hq : |T x - U x| < t / 2 :=
      lt_of_not_ge (fun hh => hn (Or.inr hh))
    have htri :
        |T x| ≤ |T x - U x| + |U x| := by
      calc
        |T x| = |(T x - U x) + U x| := by
          congr 1 <;> ring
        _ ≤ _ := abs_add_le _ _
    change t < |T x| at hx
    linarith
  have hp : μ.real P ≤ A * m / (t / 2) :=
    hweak _ ht₂
  have hq :
      μ.real Q ≤
        (∫ x, |T x - U x| ∂μ) / (t / 2) := by
    have hh := restricted_chebyshev μ
      (fun x => T x - U x)
      (hTm.sub hUm) (hTi.sub hUi)
      univ MeasurableSet.univ ht₂
    simpa only [univ_inter, Measure.restrict_univ]
      using hh
  have hq' : μ.real Q < e :=
    hq.trans_lt ((div_lt_iff₀ ht₂).mpr herr)
  have heq :
      A * m / (t / 2) = 2 * A * m / t := by
    field_simp [ne_of_gt ht]
    <;> ring
  have hbound :
      μ.real {x | t < |T x|} ≤
        μ.real P + μ.real Q :=
    (ENNReal.toReal_mono
      (measure_ne_top μ _)
      (measure_mono hsub)).trans
        (real_mass_union_le μ P Q)
  rw [heq] at hp
  dsimp [e] at hq'
  linarith

end WeakTransfer

end Mazya60.Direct

#print axioms Mazya60.Direct.approximation_radial_integrable
#print axioms Mazya60.Direct.approximation_near_bound
#print axioms Mazya60.Direct.approximation_radial_small
#print axioms Mazya60.Direct.approximation_uniform_near
#print axioms Mazya60.Direct.approximation_kernel_L1_uniform
#print axioms Mazya60.Direct.approximation_weak_one_transfer
