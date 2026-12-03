import MazyaDirectLocalStrong

/-! Remove the bounded density assumption by truncation on a compact ball. -/
open Set MeasureTheory
open scoped ENNReal

noncomputable section
namespace Mazya60.DirectTarget

/-- The local strong estimate for general measurable coefficients on unit balls. -/
theorem local_strong_of_capacity {n : ℕ} (hn : 2 < n) (i : Fin n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : E n → ℝ) (A : ℝ≥0∞),
      Measurable a → A ≠ 0 → A ≠ ⊤ → capacityBound i a A →
      ∀ (z : E n) (u : Test n),
        (∫⁻ x in Metric.closedBall z 1, ENNReal.ofReal ((a x * D i u.1 x)^2)) ≤
          (ENNReal.ofReal C * A) * energy u := by
  obtain ⟨C, hC, hlocal⟩ :=
    strong_of_capacity_bounded_supported hn i (isCompact_closedBall (0 : E n) 1)
  refine ⟨C, hC, ?_⟩
  intro a A ha hA0 hA hcap z u
  let Q := Metric.closedBall z 1
  have hQ : IsCompact Q := isCompact_closedBall _ _
  let b (N : ℕ) := Q.indicator (fun x => Real.sqrt (min ((a x)^2) (N : ℝ)))
  have hbm (N : ℕ) : Measurable (b N) :=
    ((ha.pow_const (2 : ℕ)).min measurable_const).sqrt.indicator hQ.measurableSet
  have hbs (N : ℕ) : HasCompactSupport (b N) := by
    apply IsCompact.of_isClosed_subset hQ isClosed_closure
    apply closure_minimal _ hQ.isClosed
    intro x hx
    by_contra hxQ
    exact hx (indicator_of_notMem hxQ _)
  have hbq (N : ℕ) (x : E n) : (b N x)^2 = Q.indicator (fun x => min ((a x)^2) (N:ℝ)) x := by
    by_cases hx : x ∈ Q
    · simp [b, hx, Real.sq_sqrt (le_min (sq_nonneg _) (Nat.cast_nonneg N))]
    · simp [b, hx]
  have hbdom (N : ℕ) (x : E n) : (b N x)^2 ≤ (a x)^2 := by
    rw [hbq]
    by_cases hx : x ∈ Q
    · simp [hx]
    · simpa [hx] using sq_nonneg (a x)
  have hcapb (N : ℕ) : capacityBound i (b N) A := by
    intro K hK
    apply (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hbdom N x)).trans
    exact hcap K hK
  have hblocal (N : ℕ) : strongBound i (b N) (ENNReal.ofReal C * A) := by
    apply hlocal (b N) A z (hbm N) (hbs N) _ _ hA0 hA (hcapb N)
    · intro x hx
      apply indicator_of_notMem
      simpa [Q, Metric.mem_closedBall, dist_eq_norm] using hx
    · refine ⟨N, fun x => ?_⟩
      rw [hbq]
      by_cases hx : x ∈ Q <;> simp [hx]
  let F (N : ℕ) (x : E n) := ENNReal.ofReal ((b N x * D i u.1 x)^2)
  have hm (N : ℕ) : Measurable (F N) :=
    (((hbm N).mul (derivativeTest u i).2.1.continuous.measurable).pow_const
      (2 : ℕ)).ennreal_ofReal
  have hmono : Monotone F := by
    intro N M hNM x
    change ENNReal.ofReal ((b N x * D i u.1 x)^2) ≤ ENNReal.ofReal ((b M x * D i u.1 x)^2)
    rw [mul_pow, mul_pow, hbq, hbq]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    by_cases hx : x ∈ Q
    · simp only [indicator_of_mem hx]
      exact min_le_min le_rfl (Nat.cast_le.mpr hNM)
    · simp [hx]
  have hlim (x : E n) (hx : x ∈ Q) :
      ENNReal.ofReal ((a x * D i u.1 x)^2) = ⨆ N, F N x := by
    obtain ⟨N, hN⟩ := exists_nat_ge ((a x)^2)
    have hN' : F N x = ENNReal.ofReal ((a x * D i u.1 x)^2) := by
      change ENNReal.ofReal ((b N x * D i u.1 x)^2) = _
      rw [mul_pow, hbq, indicator_of_mem hx, min_eq_left hN, ← mul_pow]
    refine le_antisymm (hN' ▸ le_iSup (fun N => F N x) N) ?_
    refine iSup_le fun M => ENNReal.ofReal_le_ofReal ?_
    change (b M x * D i u.1 x)^2 ≤ (a x * D i u.1 x)^2
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (hbdom M x) (sq_nonneg _)
  calc
    (∫⁻ x in Q, ENNReal.ofReal ((a x * D i u.1 x)^2)) =
      ∫⁻ x in Q, ⨆ N, F N x := setLIntegral_congr_fun hQ.measurableSet hlim
    _ = ⨆ N, ∫⁻ x in Q, F N x := lintegral_iSup hm hmono
    _ ≤ _ := iSup_le fun N => (setLIntegral_le_lintegral _ _).trans (hblocal N u)

end Mazya60.DirectTarget
#print axioms Mazya60.DirectTarget.local_strong_of_capacity
