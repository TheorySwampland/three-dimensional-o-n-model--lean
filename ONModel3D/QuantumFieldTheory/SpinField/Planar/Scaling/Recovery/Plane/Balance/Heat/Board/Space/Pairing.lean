module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Twins
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Mode
import Mathlib.Tactic.Ring

/-! Entrywise heat gluing, including independent boundary sums on
the two sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open Matrix Finset
open scoped Kronecker

variable {I J X Y : Type} [Fintype J]

def pairing (T : Matrix J J ℝ) (x y : J → ℝ) : ℝ :=
  ∑ i, ∑ j, T i j * (x i * y j)

theorem sew_entry (A : J → Matrix I I ℝ) (T : Matrix J J ℝ) (x y : I × I) :
    Board.sew A T x y = pairing T (fun i => A i x.1 y.1) (fun j => A j x.2 y.2) := by
  simp only [Board.sew,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,kroneckerMap_apply,pairing]

theorem pairing_flip {T : Matrix J J ℝ} (h : T.IsHermitian) (x y : J → ℝ) :
    pairing T x y = pairing T y x := by
  have hs : Tᵀ = T := by rw [← conjTranspose_eq_transpose_of_trivial,h.eq]
  rw [pairing,pairing,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show T j i = T i j from congrArg (fun A : Matrix J J ℝ => A i j) hs,mul_comm (x j)]

theorem pairing_twins (T : Matrix J J ℝ) (x y : Bool → J → ℝ) :
    pairing (twins T) (fun i => ∏ s, x s (i s)) (fun j => ∏ s, y s (j s)) =
      ∏ s, pairing T (x s) (y s) := by
  simp only [twins,pairing,Matrix.of_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

theorem pairing_sum [Fintype X] [Fintype Y] (T : Matrix J J ℝ)
    (a : X → ℝ) (b : Y → ℝ) (x : X → J → ℝ) (y : Y → J → ℝ) :
    pairing T (fun i => ∑ s, a s * x s i) (fun j => ∑ t, b t * y t j) =
      ∑ s, ∑ t, a s * b t * pairing T (x s) (y t) := by
  simp only [pairing,Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

theorem pairing_kernel [Fintype X] (T : Matrix J J ℝ) (a : X → ℝ) (p q : X → J → ℝ)
    (h : ∀ i j, T i j = ∑ s, a s * p s i * q s j) (x y : J → ℝ) :
    pairing T x y = ∑ s, a s * (∑ i, p s i * x i) * (∑ j, q s j * y j) := by
  simp only [pairing,h,Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs =>
    lhs
    rw [Finset.mul_sum]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun j _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
end
