module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Belt.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Double
import Mathlib.Tactic.Ring

/-! The two open columns have one common row expansion. Each term has
the two independent horizontal weights, the four faces, and the two
vertical legs of the combined row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open Balance.Joint Balance.Heat
open _root_.Matrix
open scoped Classical Kronecker

private theorem legs_flatten (n : ℕ) (m y : ℕ+) (a b : Spins n m y) :
    Board.Layer.legs n (flatten n m y a) (flatten n m y b) =
      Board.Layer.legs n a.1 b.1 * Board.Layer.legs n a.2 b.2 := by
  unfold Board.Layer.legs
  rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
  rfl

private theorem legs_rim (n : ℕ) (m y : ℕ+) (x : Spins n m y) (p : Faces n y) :
    Board.Layer.legs n (flatten n m y x ∘ pin m y) (rim n y p) =
      Board.Layer.legs n (x.1 ∘ Column.Layer.bind m y) p.1 *
        Board.Layer.legs n (x.2 ∘ Column.Layer.bind m y) p.2 := by
  unfold Board.Layer.legs
  rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
  rfl

theorem pair_layer (n : ℕ) (m y : ℕ+) {X Y : Type}
    (e : X × Y ≃ Faces n y) (r : X × Y) (i j : Spins n m y) :
    Column.pairLayer (Column.Layer.layer n m y) e r i j =
      ∑ x : Spins n m y, cost n m y x *
        Board.Layer.legs n (flatten n m y x ∘ pin m y) (rim n y (e r)) *
        Board.Layer.legs n (flatten n m y x) (flatten n m y i) *
        Board.Layer.legs n (flatten n m y x) (flatten n m y j) := by
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  rw [Fintype.sum_prod_type]
  simp only [Column.pairLayer, kronecker_apply, Column.Layer.layer, Board.Layer.layer,
    Matrix.of_apply, cost, legs_rim, legs_flatten]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
