module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Rank.Tensor
import Mathlib.Data.Fin.Tuple.Basic

/-! A pointwise crossing identity passes to the full word with both end indices open. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column

open Matrix
open Optimize (D)
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker


open Heat.Board.Time (interval slab)

variable {I J U K : Type} [Fintype U]

def crossLayer (A : U × K → Matrix I I ℝ) (B : U × K → Matrix J J ℝ)
    (p : K × K) : Matrix (I × J) (I × J) ℝ :=
  ∑ u, A (u,p.1) ⊗ₖ B (u,p.2)

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem cross_interval (A : U × K → Matrix I I ℝ) (B : U × K → Matrix J J ℝ)
    (L : ℕ) (x y : Fin L → K) :
    interval (crossLayer A B) L (fun t => (x t,y t)) =
      ∑ u : Fin L → U, interval A L (fun t => (u t,x t)) ⊗ₖ
        interval B L (fun t => (u t,y t)) := by
  induction L with
  | zero =>
    simp only [interval,List.ofFn_zero,List.prod_nil,one_kronecker_one,Fintype.sum_unique]
  | succ L ih =>
    have hh := ih (fun t => x t.succ) (fun t => y t.succ)
    unfold interval at hh ⊢
    rw [← (Fin.consEquiv (fun _ : Fin (L+1) => U)).sum_comp,Fintype.sum_prod_type]
    simp only [List.ofFn_succ,List.prod_cons,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    rw [hh]
    simp only [crossLayer,Matrix.sum_mul,Matrix.mul_sum,mul_kronecker_mul]
    exact Finset.sum_comm

theorem turn_cross (A : U × K → Matrix I I ℝ) (B : U × K → Matrix J J ℝ)
    (L : ℕ) (i i' : I) (j j' : J) (x y : Fin L → K) :
    ((turn (slab A L))ᵀ * turn (slab B L)) ((i,i'),x) ((j,j'),y) =
      interval (crossLayer A B) L (fun t => (x t,y t)) (i,j) (i',j') := by
  rw [cross_interval]
  simp only [turn,Matrix.mul_apply,transpose_apply,Matrix.of_apply,slab,Matrix.sum_apply,
    kronecker_apply]

omit [Fintype U] in
theorem interval_submatrix (A : U → Matrix I I ℝ) (B : U → Matrix J J ℝ)
    (e : I ≃ J) (h : ∀ u, A u = (B u).submatrix e e) (L : ℕ) (x : Fin L → U) :
    interval A L x = (interval B L x).submatrix e e := by
  induction L with
  | zero =>
    ext i j
    simp [interval,Matrix.one_apply]
  | succ L ih =>
    have ht := ih (fun i => x i.succ)
    unfold interval at ht ⊢
    rw [List.ofFn_succ,List.prod_cons,List.ofFn_succ (n := L) (f := fun t => B (x t)),
      List.prod_cons,ht,h,submatrix_mul_equiv]

def onWord (A : U × K → Matrix I I ℝ) (L : ℕ) :
    (Fin L → K) × (Fin L → U) → Matrix I I ℝ :=
  fun p => interval A L (fun t => (p.2 t,p.1 t))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column
end
