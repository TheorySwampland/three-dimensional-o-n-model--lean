module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Opposite

/-! Balance in a single replica eliminates six of the nine allocations.
When both marks lie in that replica, only one allocation survives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal

open Collision.Projection (lead tail)

def diagonal (A B : ℕ → ℝ) := 2 * (A 1 * B 1) - A 0 * B 2 - A 2 * B 0

theorem diagonal_add (A B : ℕ → ℝ) : diagonal A B + diagonal B A = Top.opposite A B := by
  unfold diagonal Top.opposite
  ring

variable {k : ℕ} {F : Matrix} {s : ℝ}

theorem balanced (hs : s ≠ 0) (hz : ∀ c i j, i+j ≠ k+2 → F c i j (k+2) = 0) :
    couple k (lead s) (tail s) F (k+2) (k+2) =
      diagonal (fun i => F true i (k+2-i) (k+2)) (fun i => F false i (k+2-i) (k+2)) := by
  simp only [couple, Coupled.product, Evolution.combine, Evolution.weight, lead, tail,
    Bool.false_eq_true, ↓reduceIte, Nat.zero_add, one_mul, diagonal, Nat.sub_zero, Nat.add_sub_cancel,
    show k+2-1 = k+1 by omega]
  simp only [hz true 2 (k+2) (by omega), hz true 2 (k+1) (by omega),
    hz true 0 k (by omega), hz true 0 (k+1) (by omega),
    hz true 1 (k+2) (by omega), hz true 1 k (by omega),
    zero_mul, mul_zero, zero_add, add_zero]
  field_simp
  ring

theorem two_marks (o : Bool) (hz : ∀ i j, i+j ≠ k → F o i j (k+2) = 0) :
    couple k (lead s) (tail s) F (k+2) (k+2) =
      -(F o 0 k (k+2) * F (!o) 2 (k+2) (k+2)) := by
  simp only [couple, Coupled.product, Evolution.combine, Evolution.weight, lead, tail,
    Bool.false_eq_true, ↓reduceIte, Nat.zero_add, one_mul]
  cases o <;> simp only [hz 2 (k+2) (by omega), hz 2 (k+1) (by omega), hz 2 k (by omega),
    hz 0 (k+2) (by omega), hz 0 (k+1) (by omega), hz 1 (k+2) (by omega),
    hz 1 (k+1) (by omega), hz 1 k (by omega), Bool.not_true, Bool.not_false,
    zero_mul, mul_zero, zero_add, add_zero] <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal
end
