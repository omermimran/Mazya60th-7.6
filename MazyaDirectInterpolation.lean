import Mathlib

/-! Version 2, section 3.5: exact one-dimensional integrals and the
pointwise identities used after Tonelli. We specialize to p=3/2 and 3.
These lemmas are not the full interpolation proof: the exchanges of
integrals, layer-cake representations, and weighted Cauchy-Schwarz on
functions still need to be connected to these calculations. -/
open Set MeasureTheory
noncomputable section
namespace Mazya60.Direct

/-- The tail for the final strong-L3 to strong-L2 step. -/
theorem tail_minus_two {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi r, t ^ (-2 : ℝ)) = r⁻¹ := by
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr]
  norm_num [Real.rpow_neg_one]

/-- The tail for the weighted Hardy estimate. -/
theorem tail_minus_five_fourths {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi r, t ^ (-5/4 : ℝ)) = 4 * r ^ (-1/4 : ℝ) := by
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-5/4 : ℝ) < -1) hr]
  rw [show (-5/4 : ℝ) + 1 = -1/4 by norm_num]
  ring

/-- The truncated integrals at the other end of the distribution scale. -/
theorem head_rpow {r b : ℝ} (hr : 0 < r) (hb : -1 < b) :
    (∫ t in (0 : ℝ)..r, t ^ b) = r ^ (b+1)/(b+1) := by
  have hh := integral_rpow (a := (0 : ℝ)) (b := r) (r := b)
  have hb' : 0 < b+1 := by linarith
  rw [hh (Or.inl hb)]
  simp [Real.zero_rpow (ne_of_gt hb')]

/-- First moment calculation after swapping the order of integration. -/
theorem interp_head_half {r : ℝ} (hr : 0 < r) :
    (∫ t in (0 : ℝ)..r, t ^ (-1/2 : ℝ)) = 2 * r ^ (1/2 : ℝ) := by
  rw [head_rpow hr (by norm_num : -1 < (-1/2 : ℝ))]
  rw [show (-1/2 : ℝ) + 1 = 1/2 by norm_num]
  ring

/-- Weight integral used in the weighted Cauchy-Schwarz argument. -/
theorem interp_head_quarter {r : ℝ} (hr : 0 < r) :
    (∫ t in (0 : ℝ)..r, t ^ (-3/4 : ℝ)) = 4 * r ^ (1/4 : ℝ) := by
  rw [head_rpow hr (by norm_num : -1 < (-3/4 : ℝ))]
  rw [show (-3/4 : ℝ) + 1 = 1/4 by norm_num]
  ring

/-- The pointwise weight cancellation in the Hardy estimate. -/
theorem hardy_weight_cancel {s : ℝ} (hs : 0 < s) :
    4 * s ^ (3/4 : ℝ) * (4 * s ^ (-1/4 : ℝ)) = 16 * s ^ (1/2 : ℝ) := by
  calc
    _ = 16 * (s ^ (3/4 : ℝ) * s ^ (-1/4 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hs]; norm_num

/-- The final L2 distribution estimate, after the two Tonelli identities.
The inputs are the integrals of the two terms, NOT strong L2 boundedness. -/
theorem final_interpolation_arithmetic {out inp I₁ I₂ A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : out ≤ 8*(A*I₁+B*I₂)) (h₁ : I₁ = inp) (h₂ : I₂ = 2*inp) :
    out ≤ 8*(A+2*B)*inp := by
  rw [h₁, h₂] at h
  calc
    out ≤ 8*(A*inp+B*(2*inp)) := h
    _ = _ := by ring

end Mazya60.Direct
#print axioms Mazya60.Direct.tail_minus_two
#print axioms Mazya60.Direct.tail_minus_five_fourths
#print axioms Mazya60.Direct.head_rpow
#print axioms Mazya60.Direct.interp_head_half
#print axioms Mazya60.Direct.interp_head_quarter
#print axioms Mazya60.Direct.hardy_weight_cancel
#print axioms Mazya60.Direct.final_interpolation_arithmetic
