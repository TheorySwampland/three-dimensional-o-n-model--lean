module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair.Cut
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Heap
import Mathlib.Tactic

/-! The even and odd responses of one sign attached by a single edge.
Both leave a factor quadratic in its amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair

open MeasureTheory Function Stiffness.Predict LeeYang Large
open scoped InnerProductSpace


/-- Hyperbolic sine divided by its argument, extended by one at zero. -/
def response (z : ℝ) : ℝ := if z = 0 then 1 else Real.sinh z / z

theorem response_mul (z : ℝ) : z * response z = Real.sinh z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [response, ite_eq_right hz, mul_div_cancel₀ _ hz]

theorem response_bounds {z : ℝ} (hz : |z| ≤ 1) :
    1 ≤ response z ∧ response z ≤ Real.exp 1 := by
  by_cases h : z = 0
  · simp [response, h]
  have hp := sq_pos_of_ne_zero h
  have hs := Moderate.Site.sinh_sandwich (y := 1) zero_le_one le_rfl hz
  rw [one_mul, one_mul, ← response_mul] at hs
  constructor
  · apply le_of_mul_le_mul_left _ hp
    nlinarith only [hs.1]
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [hs.2]

private theorem unit_hyperbolic (s t : ℤˣ) (a b : ℝ) :
    Real.sinh (Sign.unit s * a * (Sign.unit t * b)) =
        Sign.unit s * Sign.unit t * Real.sinh (a * b) ∧
    Real.cosh (Sign.unit s * a * (Sign.unit t * b)) = Real.cosh (a * b) := by
  rcases Sign.unit_eq s with hs | hs <;> rcases Sign.unit_eq t with ht | ht <;>
    simp [hs, ht]

variable {V : Type} [DecidableEq V] {i k x : V}

/-- The remaining observable when the pendant sign has been summed out. -/
def leg (i k x : V) (ξ : V → ℝ) : ℝ := if i = k then 1 else ξ x * ξ k

def gain (i k : V) (z : ℝ) : ℝ := if i = k then Real.cosh z else response z

theorem gain_bounds (i k : V) {z : ℝ} (hz : |z| ≤ 1) :
    1 ≤ gain i k z ∧ gain i k z ≤ Real.exp 1 := by
  unfold gain
  split_ifs
  · exact ⟨Real.one_le_cosh _, Moderate.Site.cosh_le_exp_one hz⟩
  exact response_bounds hz

theorem even_sign (s t : ℤˣ) (a b : ℝ) :
    (Sign.unit s * a) ^ 2 * Real.cosh (Sign.unit s * a * (Sign.unit t * b)) =
      a ^ 2 * Real.cosh (a * b) := by
  rw [(unit_hyperbolic s t a b).2, mul_pow, Sign.unit_sq, one_mul]

theorem odd_sign (s t : ℤˣ) (a b : ℝ) :
    Sign.unit s * a * Real.sinh (Sign.unit s * a * (Sign.unit t * b)) =
      a ^ 2 * response (a * b) * (Sign.unit t * b) := by
  rw [(unit_hyperbolic s t a b).1, ← response_mul (a * b)]
  linear_combination (a ^ 2 * Sign.unit t * b * response (a * b)) * Sign.unit_sq s

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair
end
