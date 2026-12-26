module

public import ONModel3D.StatisticalMechanics.Susceptibility.Exit.Polar
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Graph
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Deletion.Ratio

/-! Comparison of vacuum factors before and after deleting the exterior.
This is the partition quotient correction in the first-exit estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Exit

open QuantumFieldTheory.SpinField.NonGaussian
open Bridge

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (g : Bridge.Graph V E) (W : Finset V)

def inside := Prediction.mask g Wᶜ

/-- The table of squared radii with the exterior suppressed. -/
def indicator (W : Finset V) (x : V) : ℝ := if x ∈ W then 1 else 0

omit [Fintype E] in
theorem inside_edge (e : E) :
    (inside g W).coupling e = Board.restrict g.left g.right g.coupling W e := by
  by_cases hu : g.left e ∈ W <;> by_cases hv : g.right e ∈ W <;>
    simp [inside, Prediction.mask, Board.restrict, hu, hv]

theorem inside_jump (x z : V) : (inside g W).jump x z =
    if x ∈ W ∧ z ∈ W then g.jump x z else 0 := by
  rw [inside, Prediction.mask_jump]
  by_cases hx : x ∈ W <;> by_cases hz : z ∈ W <;> simp [hx,hz]

omit [Fintype E] in
theorem inside_weaken (q : V → ℝ) : (inside g W).weaken q = g.weaken (indicator W * q) := by
  funext e
  rw [Bridge.Graph.weaken, inside_edge]
  change Board.restrict _ _ _ _ _ * Real.sqrt (q (g.left e)) * Real.sqrt (q (g.right e)) = _
  by_cases hu : g.left e ∈ W <;> by_cases hv : g.right e ∈ W <;>
    simp [Bridge.Graph.weaken, Board.restrict, indicator, hu, hv]

theorem inside_vacuum (q : V → ℝ) : vacuum (inside g W) q = vacuum g (indicator W * q) := by
  rw [vacuum, inside_weaken]
  rfl

def quotient := vacuum g 1 / vacuum (inside g W) 1

theorem quotient_pos : 0 < quotient g W := div_pos (vacuum_pos _ _) (vacuum_pos _ _)

theorem vacuum_bound {q : V → ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    vacuum g q ≤ quotient g W * vacuum (inside g W) q := by
  have hi : 0 ≤ indicator W := fun _ => ite_nonneg zero_le_one le_rfl
  have hi' : indicator W ≤ 1 := by intro x; simp only [indicator, Pi.one_apply]; split <;> simp
  have h := Prediction.vacuum_cross g hi hi' hq hq'
  rw [quotient, inside_vacuum, inside_vacuum, mul_one, div_mul_eq_mul_div, le_div_iff₀ (vacuum_pos _ _),
    mul_comm (vacuum g 1)]
  exact h

theorem source_bound {q : V → ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (z y : V) :
    source g q z y ≤ quotient g W * response g 1 z y * vacuum (inside g W) q := by
  rw [source_eq]
  exact (mul_le_mul (vacuum_bound g W hq hq') (response_mono g hq' z y)
    (response_nonneg _ _ _ _) (mul_nonneg (quotient_pos _ _).le (vacuum_pos _ _).le)).trans_eq
      (mul_right_comm _ _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Exit
end
