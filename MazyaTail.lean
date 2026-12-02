import Mathlib

/-!
# Mazya 60: the far-field estimate

The abstract shell estimates are applied to the metric dyadic partition.
Ball growth supplies the shell masses and kernel regularity controls the
far indicator oscillation.
-/

open Set MeasureTheory
open scoped BigOperators

noncomputable section
namespace Mazya60.Tail

/-- Algebraic cancellation underlying the annular argument. -/
theorem annular_algebra (d k : ℕ) {ell : ℝ} (hell : 0 < ell)
    (C A : ℝ) :
    (C * ell / (ell * (2 : ℝ)^k)^(d+1)) *
        (A * (2 * (ell * (2 : ℝ)^k))^d) =
      (C * A * (2 : ℝ)^d) * (1 / 2 : ℝ)^k := by
  have hr : 0 < ell * (2 : ℝ)^k := mul_pos hell (by positivity)
  have hr0 : ell * (2 : ℝ)^k ≠ 0 := ne_of_gt hr
  rw [pow_succ (ell * (2 : ℝ)^k) d,
    mul_pow (2 : ℝ) (ell * (2 : ℝ)^k) d, div_pow, one_pow]
  field_simp [ne_of_gt hell, hr0, pow_ne_zero d hr0] <;> ring

/-- The integral of the absolute value of a kernel difference on a
    single annulus, assuming the corresponding pointwise and mass bounds. -/
theorem one_shell_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (S : Set X) (hS : MeasurableSet S) (F : X → ℝ)
    (hF : IntegrableOn F S μ) (d k : ℕ)
    {ell C A : ℝ} (hell : 0 < ell) (hC : 0 ≤ C)
    (hmass : μ.real S ≤ A * (2 * (ell * (2 : ℝ)^k))^d)
    (hkernel : ∀ y ∈ S,
      abs (F y) ≤ C * ell / (ell * (2 : ℝ)^k)^(d+1)) :
    (∫ y in S, abs (F y) ∂μ) ≤
      (C * A * (2 : ℝ)^d) * (1 / 2 : ℝ)^k := by
  let b : ℝ := C * ell / (ell * (2 : ℝ)^k)^(d+1)
  have hb : 0 ≤ b := by
    dsimp [b]
    positivity
  have hc : IntegrableOn (fun _ : X => b) S μ := integrable_const b
  have hi : (∫ y in S, abs (F y) ∂μ) ≤ b * μ.real S := by
    have hh := setIntegral_mono_on hF.abs hc hS hkernel
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hh
  calc
    (∫ y in S, abs (F y) ∂μ) ≤ b * μ.real S := hi
    _ ≤ b * (A * (2 * (ell * (2 : ℝ)^k))^d) :=
      mul_le_mul_of_nonneg_left hmass hb
    _ = _ := annular_algebra d k hell C A

/-- Sum the annular estimates. S k are the dyadic shells in the far field.
    Their geometry and integrability are explicit assumptions. -/
theorem far_field_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (S : ℕ → Set X) (hS : ∀ k, MeasurableSet (S k))
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j)))
    (F : X → ℝ) (hF : IntegrableOn F (⋃ k, S k) μ)
    (d : ℕ) {ell C A : ℝ} (hell : 0 < ell) (hC : 0 ≤ C)
    (hmass : ∀ k, μ.real (S k) ≤ A * (2 * (ell * (2 : ℝ)^k))^d)
    (hkernel : ∀ k y, y ∈ S k →
      abs (F y) ≤ C * ell / (ell * (2 : ℝ)^k)^(d+1)) :
    abs (∫ y in ⋃ k, S k, F y ∂μ) ≤ 2 * C * A * (2 : ℝ)^d := by
  let I : ℕ → ℝ := fun k => ∫ y in S k, abs (F y) ∂μ
  let L : ℝ := C * A * (2 : ℝ)^d
  have hshell : ∀ k, I k ≤ L * (1 / 2 : ℝ)^k := by
    intro k
    exact one_shell_bound μ (S k) (hS k) F
      (hF.mono_set (subset_iUnion S k)) d k hell hC (hmass k) (hkernel k)
  have hsum : HasSum I (∫ y in ⋃ k, S k, abs (F y) ∂μ) :=
    hasSum_integral_iUnion hS hdis hF.abs
  have hgeom : HasSum (fun k : ℕ => (1 / 2 : ℝ)^k) (2 : ℝ) := by
    convert hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) using 1 <;> norm_num
  have hmajor : HasSum (fun k : ℕ => L * (1 / 2 : ℝ)^k) (L * 2) :=
    hgeom.mul_left L
  have hle := Summable.tsum_le_tsum hshell hsum.summable hmajor.summable
  rw [hsum.tsum_eq, hmajor.tsum_eq] at hle
  calc
    abs (∫ y in ⋃ k, S k, F y ∂μ) ≤
        ∫ y in ⋃ k, S k, abs (F y) ∂μ := abs_integral_le_integral_abs
    _ ≤ L * 2 := hle
    _ = 2 * C * A * (2 : ℝ)^d := by dsimp [L]; ring

/-- The previous bound applies directly to the far part of T1, once its
    difference is represented by an integral of the kernel difference. -/
theorem far_field_oscillation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (S : ℕ → Set X) (hS : ∀ k, MeasurableSet (S k))
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j)))
    (Q : Set X) (F : X → X → ℝ) (g : X → ℝ)
    (d : ℕ) {ell C A : ℝ} (hell : 0 < ell) (hC : 0 ≤ C)
    (hmass : ∀ k, μ.real (S k) ≤ A * (2 * (ell * (2 : ℝ)^k))^d)
    (hF : ∀ x ∈ Q, IntegrableOn (F x) (⋃ k, S k) μ)
    (hkernel : ∀ x ∈ Q, ∀ k y, y ∈ S k →
      abs (F x y) ≤ C * ell / (ell * (2 : ℝ)^k)^(d+1))
    (hg : ∀ x ∈ Q, g x = ∫ y in ⋃ k, S k, F x y ∂μ) :
    ∀ x ∈ Q, abs (g x) ≤ 2 * C * A * (2 : ℝ)^d := by
  intro x hx
  rw [hg x hx]
  exact far_field_bound μ S hS hdis (F x) (hF x hx) d hell hC hmass
    (hkernel x hx)

/-- Polynomial ball growth gives the mass assumption in the shell estimate.
    The inclusion of each shell in its outer ball is the geometric input. -/
theorem shell_mass_of_growth {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (S : ℕ → Set X) (center : X) (d : ℕ) {ell A : ℝ}
    (hell : 0 < ell)
    (hgrowth : ∀ r : ℝ, 0 < r → μ.real (Metric.ball center r) ≤ A * r^d)
    (hsub : ∀ k, S k ⊆ Metric.ball center (2 * (ell * (2 : ℝ)^k))) :
    ∀ k, μ.real (S k) ≤ A * (2 * (ell * (2 : ℝ)^k))^d := by
  intro k
  have hmono : μ.real (S k) ≤ μ.real (Metric.ball center (2 * (ell * (2 : ℝ)^k))) :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hsub k))
  exact hmono.trans (hgrowth _ (by positivity))

/-- The dyadic shells partition the complement of an open ball. -/
theorem dyadic_shell_partition {X : Type*} [PseudoMetricSpace X]
    (x : X) {r : ℝ} (hr : 0 < r) :
    let S := fun j : ℕ => Metric.ball x (2 * (r * (2 : ℝ)^j)) \
      Metric.ball x (r * (2 : ℝ)^j)
    Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      (⋃ j, S j) = (Metric.ball x r)ᶜ := by
  let S := fun j : ℕ => Metric.ball x (2 * (r * (2 : ℝ)^j)) \
    Metric.ball x (r * (2 : ℝ)^j)
  have hstep (j : ℕ) : 2 * (r * (2 : ℝ)^j) = r * (2 : ℝ)^(j+1) := by
    rw [pow_succ]
    ring
  have hmono {i j : ℕ} (hij : i ≤ j) :
      r * (2 : ℝ)^i ≤ r * (2 : ℝ)^j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) hr.le
  have hdis {i j : ℕ} (hij : i < j) : Disjoint (S i) (S j) :=
    Set.disjoint_left.2 fun _ hi hj =>
      hj.2 (Metric.ball_subset_ball (by rw [hstep]; exact hmono hij) hi.1)
  refine ⟨fun i j hij => (lt_or_gt_of_ne hij).elim hdis (fun h => (hdis h).symm), ?_⟩
  change (⋃ j, S j) = (Metric.ball x r)ᶜ
  ext y
  simp only [mem_iUnion, S, mem_sdiff, mem_compl_iff, Metric.mem_ball, not_lt]
  constructor
  · rintro ⟨j, _, hy⟩
    exact (by simpa using hmono (Nat.zero_le j) : r ≤ r * (2 : ℝ)^j).trans hy
  · intro hy
    obtain ⟨j, hlo, hhi⟩ := exists_nat_pow_near ((one_le_div₀ hr).2 hy)
      (show (1 : ℝ) < 2 by norm_num)
    exact ⟨j, by rw [hstep, mul_comm r]; exact (div_lt_iff₀ hr).1 hhi,
      by rw [mul_comm r]; exact (le_div_iff₀ hr).1 hlo⟩

/-- The dyadic tail estimate with its partition and shell masses derived from
the metric and ball growth. Integrability is required only on the tail. -/
theorem far_field_bound_of_growth {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (x : X) (F : X → ℝ) (d : ℕ) {r C G : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C)
    (hgrowth : ∀ s > 0, μ.real (Metric.ball x s) ≤ G * s^d)
    (hF : IntegrableOn F (Metric.ball x r)ᶜ μ)
    (hkernel : ∀ y ∉ Metric.ball x r, |F y| ≤ C * r / (dist y x)^(d+1)) :
    |∫ y in (Metric.ball x r)ᶜ, F y ∂μ| ≤ 2 * C * G * (2 : ℝ)^d := by
  let S := fun j : ℕ => Metric.ball x (2 * (r * (2 : ℝ)^j)) \
    Metric.ball x (r * (2 : ℝ)^j)
  obtain ⟨hdis, hu⟩ : Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      (⋃ j, S j) = (Metric.ball x r)ᶜ := dyadic_shell_partition x hr
  rw [← hu] at hF ⊢
  refine far_field_bound μ S (fun _ => measurableSet_ball.diff measurableSet_ball)
    hdis F hF d hr hC (shell_mass_of_growth μ S x d hr hgrowth (fun _ => sdiff_subset)) ?_
  intro j y hy
  have hy' : y ∈ (Metric.ball x r)ᶜ := hu ▸ (mem_iUnion.2 ⟨j, hy⟩)
  have hdist : r * (2 : ℝ)^j ≤ dist y x := le_of_not_gt hy.2
  exact (hkernel y hy').trans
    (div_le_div_of_nonneg_left (mul_nonneg hC hr.le) (by positivity)
      (pow_le_pow_left₀ (by positivity) hdist _))

/-- The kernel regularity estimate gives the oscillation of the same
far indicator integral at two nearby evaluation points. -/
theorem far_indicator_oscillation {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ) (x z : X) (F : Set X) (d : ℕ) {r C G : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (hxz : dist x z ≤ r / 2)
    (hx : Integrable (K x) μ) (hz : Integrable (K z) μ)
    (hgrowth : ∀ s > 0, μ.real (Metric.ball x s) ≤ G * s^d)
    (hreg : ∀ y ≠ x, dist x z ≤ dist x y / 2 →
      |K x y - K z y| ≤ C * dist x z / (dist x y)^(d+1)) :
    |(∫ y in F \ Metric.ball x r, K x y ∂μ) -
      (∫ y in F \ Metric.ball x r, K z y ∂μ)| ≤ 2 * C * G * (2 : ℝ)^d := by
  let ν := μ.restrict F
  have heq : ν.restrict (Metric.ball x r)ᶜ = μ.restrict (F \ Metric.ball x r) := by
    rw [Measure.restrict_restrict measurableSet_ball.compl, sdiff_eq, inter_comm]
  have hi : IntegrableOn (fun y => K x y - K z y) (Metric.ball x r)ᶜ ν := by
    unfold IntegrableOn
    rw [heq]
    exact (hx.sub hz).integrableOn
  have h := far_field_bound_of_growth ν x (fun y => K x y - K z y) d hr hC
    (fun s hs => (ENNReal.toReal_mono (measure_ne_top μ _)
        (Measure.restrict_le_self (Metric.ball x s))).trans (hgrowth s hs))
    hi (by
      intro y hy
      have hy' : r ≤ dist y x := le_of_not_gt hy
      have hne : y ≠ x := by
        intro hey
        subst y
        rw [dist_self] at hy'
        exact hr.not_ge hy'
      rw [dist_comm y x] at hy' ⊢
      have hdist : dist x z ≤ dist x y / 2 := by linarith
      exact (hreg y hne hdist).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hC) (by positivity)))
  rw [heq, integral_sub hx.integrableOn hz.integrableOn] at h
  exact h

end Mazya60.Tail

#print axioms Mazya60.Tail.annular_algebra
#print axioms Mazya60.Tail.one_shell_bound
#print axioms Mazya60.Tail.far_field_bound
#print axioms Mazya60.Tail.far_field_oscillation
#print axioms Mazya60.Tail.shell_mass_of_growth
#print axioms Mazya60.Tail.dyadic_shell_partition
#print axioms Mazya60.Tail.far_field_bound_of_growth
#print axioms Mazya60.Tail.far_indicator_oscillation
