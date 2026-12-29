module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Crossing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Overlap

/-! A fixed crossing of every layer supplies the overlap bound for the
two actual active intervals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column

open Matrix
open Heat.Board.Time (slab)
open scoped Kronecker

variable {I J E F K O U : Type} [Fintype I] [Fintype J] [Fintype E] [Fintype F]
    [Fintype K] [Fintype O] [Fintype U] [DecidableEq I] [DecidableEq J] [DecidableEq E]
    [DecidableEq F] [DecidableEq U] [DecidableEq K]

theorem exchange (e : I × J ≃ E × F)
    (A : U × K → Matrix I I ℝ) (B : U × K → Matrix J J ℝ)
    (C : O × K → Matrix E E ℝ) (D' : O × K → Matrix F F ℝ) (L : ℕ)
    (h : ∀ p, crossLayer A B p = (crossLayer C D' p).submatrix e e)
    {a b : ℝ} (ha : Rank (onWord C L) a) (hb : Rank (onWord D' L) b) :
    Ends.Bound (turn (slab A L)) (turn (slab B L)) (a*b) := by
  refine overlap e (turn (slab A L)) (turn (slab B L)) ha hb ?_
  intro i i' j j' x y
  rw [turn_cross,interval_submatrix _ _ e h,cross_interval]
  simp only [Matrix.submatrix_apply,Matrix.sum_apply,kroneckerMap_apply,onWord]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column
end
