module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Wall
import Mathlib.Tactic.Ring

/-! Project the two sides and the Gram variation with the same
template weights. The outer word is the first index in the list of
facing pairs, whereas the inside basis is first in the inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset WordJet
open scoped Classical Matrix

variable {κ ι : Type} [Fintype κ] [Fintype ι]

def contract (G : Matrix κ κ Direction) (x y : κ → Direction) : Direction :=
  x ⬝ᵥ (G *ᵥ y)

theorem contract_eq (G : Matrix κ κ Direction) (x y : κ → Direction) :
    contract G x y = ∑ q : κ × κ, x q.1 * G q.1 q.2 * y q.2 := by
  rw [contract,Matrix.dot_mulVec_eq_sum_sum,Fintype.sum_prod_type,sum_comm]

theorem contract_matrix (R L : Matrix κ ι Direction) (G : Matrix κ κ Direction)
    (x y : ι → Direction) :
    contract G (R *ᵥ x) (L *ᵥ y) = contract (Rᵀ * G * L) x y := by
  rw [contract,contract,← Matrix.vecMul_transpose R,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]

def term (G H : Matrix κ κ Direction) (x y dx dy : κ → Direction) (inside : Bool) :=
  (if inside then -contract G dx y else -contract G x dy) + contract (G * H * G) x y

theorem term_matrix (R L : Matrix κ ι Direction) (G : Matrix κ κ Direction)
    (H : Matrix ι ι Direction) (x y dx dy : ι → Direction) (inside : Bool) :
    term G (L * H * Rᵀ) (R *ᵥ x) (L *ᵥ y) (R *ᵥ dx) (L *ᵥ dy) inside =
      term (Rᵀ * G * L) H x y dx dy inside := by
  simp only [term,contract_matrix,Matrix.mul_assoc]

theorem term_eq (G H : Matrix κ κ Direction) (x y dx dy : κ → Direction) (inside : Bool) :
    term G H x y dx dy inside =
      ∑ q : κ × κ,
        ((if inside then -(y q.1 * G q.2 q.1 * dx q.2) else -(x q.2 * G q.2 q.1 * dy q.1)) +
          y q.1 * x q.2 * (G * H * G) q.2 q.1) := by
  cases inside <;>
    simp only [term,contract,Matrix.dot_mulVec_eq_sum_sum,Fintype.sum_prod_type,
      Bool.false_eq_true,ite_false,ite_true,← sum_neg_distrib,← sum_add_distrib] <;>
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_ <;> ring

theorem link_pair (G H : Matrix κ κ Direction) (q : κ × κ) :
    (G * H * G) q.2 q.1 =
      ∑ p : κ × κ, G q.2 p.1 * G p.2 q.1 * H p.1 p.2 := by
  rw [link,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (G j q.1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
