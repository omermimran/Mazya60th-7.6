import Mathlib

open Set MeasureTheory
open scoped ENNReal BigOperators ContDiff

noncomputable section

namespace Mazya60

-- Abstract capacity argument: X is the domain, U is the test space.
-- D is the directional derivative and energy is the squared Sobolev norm.
section Core

variable {X U : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [T2Space X] [BorelSpace X]

def capD (D : U → X → ℝ) (energy : U → ℝ≥0∞)
    (K : Set X) : ℝ≥0∞ :=
  ⨅ u : {v : U // ∀ x ∈ K, 1 ≤ D v x}, energy u.1

def mass (ν : Measure X) (a : X → ℝ) (K : Set X) : ℝ≥0∞ :=
  ∫⁻ x in K, ENNReal.ofReal ((a x)^2) ∂ν

def rhoCore (ν : Measure X) (a : X → ℝ)
    (D : U → X → ℝ) (energy : U → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ K : {s : Set X // IsCompact s}, mass ν a K.1 / capD D energy K.1

-- The integral over K is bounded by the weighted derivative integral.
theorem mass_le_weightedIntegral (ν : Measure X) (a g : X → ℝ)
    (K : Set X) (hK : MeasurableSet K)
    (hg : ∀ x ∈ K, 1 ≤ g x) :
    mass ν a K ≤ ∫⁻ x, ENNReal.ofReal ((a x * g x)^2) ∂ν := by
  classical
  unfold mass
  rw [← lintegral_indicator hK]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
    apply ENNReal.ofReal_le_ofReal
    have hgx : 1 ≤ g x := hg x hx
    have hs : (1 : ℝ) ≤ (g x)^2 := by
      nlinarith [sq_nonneg (g x - 1)]
    rw [mul_pow]
    calc
      (a x)^2 = (a x)^2 * 1 := by ring
      _ ≤ (a x)^2 * (g x)^2 :=
        mul_le_mul_of_nonneg_left hs (sq_nonneg (a x))
  · simp [hx]

-- Taking the infimum over all admissible test functions.
theorem mass_le_capacity (ν : Measure X) (a : X → ℝ)
    (D : U → X → ℝ) (energy : U → ℝ≥0∞)
    {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hstrong : ∀ u : U,
      (∫⁻ x, ENNReal.ofReal ((a x * D u x)^2) ∂ν) ≤ C * energy u)
    (K : Set X) (hK : MeasurableSet K) :
    mass ν a K ≤ C * capD D energy K := by
  have hcap : mass ν a K / C ≤ capD D energy K := by
    unfold capD
    apply le_iInf
    intro u
    apply (ENNReal.div_le_iff hC0 hCtop).2
    calc
      mass ν a K ≤ ∫⁻ x, ENNReal.ofReal ((a x * D u.1 x)^2) ∂ν :=
        mass_le_weightedIntegral ν a (D u.1) K hK u.2
      _ ≤ C * energy u.1 := hstrong u.1
      _ = energy u.1 * C := mul_comm _ _
  have h := (ENNReal.div_le_iff hC0 hCtop).1 hcap
  simpa only [mul_comm] using h

-- Taking the supremum over compact sets gives the necessity direction.
theorem rho_le_of_strong (ν : Measure X) (a : X → ℝ)
    (D : U → X → ℝ) (energy : U → ℝ≥0∞)
    {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hstrong : ∀ u : U,
      (∫⁻ x, ENNReal.ofReal ((a x * D u x)^2) ∂ν) ≤ C * energy u) :
    rhoCore ν a D energy ≤ C := by
  unfold rhoCore
  apply iSup_le
  intro K
  exact ENNReal.div_le_of_le_mul
    (mass_le_capacity ν a D energy hC0 hCtop hstrong K.1 K.2.measurableSet)

end Core

-- Concrete realization on R^n. The finite product norm gives the same
-- Frechet derivatives as the equivalent Euclidean norm.
abbrev Space (n : ℕ) := Fin n → ℝ

def Test (n : ℕ) :=
  {u : Space n → ℝ // ContDiff ℝ ∞ u ∧ HasCompactSupport u}

-- Partial derivative in coordinate i.
def partialD {n : ℕ} (i : Fin n) (u : Space n → ℝ) (x : Space n) : ℝ :=
  (fderiv ℝ u x) (fun j => if j = i then 1 else 0)

-- Classical Laplacian, sum of second coordinate derivatives.
def laplace {n : ℕ} (u : Space n → ℝ) (x : Space n) : ℝ :=
  ∑ j : Fin n, partialD j (partialD j u) x

-- Squared Bessel H^2 norm on smooth compactly supported functions:
-- ||(1 - Delta)u||_2^2.
def H2Energy {n : ℕ} (u : Test n) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((u.1 x - laplace u.1 x)^2)
    ∂(volume : Measure (Space n))

def directionalCapacity {n : ℕ} (i : Fin n) (K : Set (Space n)) : ℝ≥0∞ :=
  capD (fun u : Test n => partialD i u.1) H2Energy K

def rho {n : ℕ} (i : Fin n) (a : Space n → ℝ) : ℝ≥0∞ :=
  rhoCore volume a (fun u : Test n => partialD i u.1) H2Energy

-- Final theorem: if the squared weighted Sobolev estimate holds with
-- finite positive constant C, then rho(a) <= C. Holds in any dimension
-- with a chosen coordinate, hence in particular for n > 3 and i = n-1.
theorem necessity {n : ℕ} (i : Fin n) (a : Space n → ℝ)
    {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hstrong : ∀ u : Test n,
      (∫⁻ x, ENNReal.ofReal ((a x * partialD i u.1 x)^2)
        ∂(volume : Measure (Space n))) ≤ C * H2Energy u) :
    rho i a ≤ C := by
  exact rho_le_of_strong volume a (fun u : Test n => partialD i u.1)
    H2Energy hC0 hCtop hstrong

-- Finiteness is the qualitative necessity implication in Problem 60.
theorem rho_finite {n : ℕ} (i : Fin n) (a : Space n → ℝ)
    {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hstrong : ∀ u : Test n,
      (∫⁻ x, ENNReal.ofReal ((a x * partialD i u.1 x)^2)
        ∂(volume : Measure (Space n))) ≤ C * H2Energy u) :
    rho i a < ⊤ :=
  lt_of_le_of_lt (necessity i a hC0 hCtop hstrong) (lt_top_iff_ne_top.mpr hCtop)

end Mazya60

#print axioms Mazya60.necessity
#print axioms Mazya60.rho_finite
