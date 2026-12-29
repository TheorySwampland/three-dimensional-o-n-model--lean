module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Reflection
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

/-! The two factorizations of the same doubled layer. Opening the
time bonds gives a positive real Gram transfer. Closing those bonds
instead gives the usual transfer on the pair of spin tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Layer

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

variable {X I J : Type} [Fintype X] [Fintype I]
    (c : X → ℝ) (v : X → J → ℝ) (a : X → I → ℝ) (w : X × X → ℝ)

def layer (i : I) : Matrix J J ℝ :=
  Matrix.of fun j k => ∑ x, c x * a x i * v x j * v x k

def link : Matrix (X × X) (J × J) ℝ :=
  Matrix.of fun x j => w x * v x.1 j.1 * v x.2 j.2

omit [Fintype I] in
theorem hermitian (i : I) : (layer c v a i).IsHermitian := by
  rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
  ext j k
  exact Finset.sum_congr rfl fun x _ => mul_right_comm ..

theorem reflected_layer (hw : ∀ x y, c x * c y * ∑ i, a x i * a y i = w (x,y)^2) :
    reflected (layer c v a) = (link v w)ᵀ * link v w := by
  ext ⟨j,k⟩ ⟨l,m⟩
  simp only [reflected,Matrix.sum_apply,kronecker_apply,layer,Matrix.of_apply,Matrix.mul_apply,
    Matrix.transpose_apply,link,Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc
    _ = c x * c y * (∑ i, a x i * a y i) * (v x j * v y k * v x l * v y m) := by
      rw [Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [hw]; ring

variable [Fintype J]

omit [Fintype I] [Fintype X] in
theorem close (x y : X × X) :
    (link v w * (link v w)ᵀ) x y =
      w x * w y * ((∑ j, v x.1 j * v y.1 j) * (∑ k, v x.2 k * v y.2 k)) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [link,Matrix.of_apply,Matrix.transpose_apply]
  ring

variable [DecidableEq X] [DecidableEq J] {Y : Type} [Fintype Y] [DecidableEq Y]

theorem transfer_eq (e : (X × X) ≃ Y) (T : Matrix Y Y ℝ)
    (hw : ∀ x y, c x * c y * ∑ i, a x i * a y i = w (x,y)^2)
    (he : Matrix.reindex e e (link v w * (link v w)ᵀ) = T) :
    let A := reflected (layer c v a)
    A.PosSemidef ∧ ‖A‖ = ‖T‖ ∧ ∀ m : ℕ, 0 < m → (A^m).trace = (T^m).trace := by
  dsimp only
  rw [reflected_layer c v a w hw,← he]
  refine ⟨?_,(norm_swap _).trans (norm_reindex e _).symm,fun m hm => ?_⟩
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self _
  · rw [trace_reindex]
    exact Matrix.trace_mul_pow_comm_of_ne_zero _ _ hm.ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Layer
end
