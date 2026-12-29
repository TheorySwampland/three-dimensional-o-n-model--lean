module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Reflection
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Basic.Real.Star
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-! Ordered products of time-layer amplitudes and the reshuffled slab Gram matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Time

open Matrix
open scoped Kronecker

variable {I J K : Type} [Fintype J] [DecidableEq J]

/-- Contract the internal time legs in increasing time order. -/
def interval (A : I → Matrix J J ℝ) (L : ℕ) (w : Fin L → I) : Matrix J J ℝ :=
  (List.ofFn (fun t => A (w t))).prod

theorem interval_reverse (A : I → Matrix J J ℝ) (hA : ∀ i, (A i).IsHermitian)
    (L : ℕ) (w : Fin L → I) :
    interval A L (fun t => w t.rev) = (interval A L w)ᵀ := by
  induction L with
  | zero => simp only [interval, List.ofFn_zero, List.prod_nil, transpose_one]
  | succ L ih =>
    have hfirst : interval A (L+1) (fun t => w t.rev) =
        A (w (Fin.last L)) * interval A L (fun t => w t.rev.castSucc) := by
      simp only [interval, List.ofFn_succ, List.prod_cons, Fin.rev_zero, Fin.rev_succ]
    have hlast : interval A (L+1) w =
        interval A L (fun t => w t.castSucc) * A (w (Fin.last L)) := by
      simp only [interval, List.ofFn_succ_last, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one]
    rw [hfirst, hlast, transpose_mul, ← ih, ← conjTranspose_eq_transpose_of_trivial,
      (hA _).eq]

variable [Fintype I]

theorem reflected_interval (A : I → Matrix J J ℝ) (L : ℕ) :
    reflected (interval A L) = (reflected A) ^ L := by
  induction L with
  | zero =>
    simp only [reflected, interval, Fintype.sum_unique, List.ofFn_zero, List.prod_nil,
      one_kronecker_one, pow_zero]
  | succ L ih =>
    unfold reflected at ih ⊢
    rw [← (Fin.consEquiv (fun _ : Fin (L+1) => I)).sum_comp, Fintype.sum_prod_type,
      pow_succ', ← ih, Matrix.sum_mul]
    simp only [interval, Fin.consEquiv_apply, List.ofFn_succ, List.prod_cons, Fin.cons_zero,
      Fin.cons_succ, mul_kronecker_mul, Matrix.mul_sum]

/-- Group the side legs into two words and the two time ends into one column. -/
def slab (A : I × K → Matrix J J ℝ) (L : ℕ) :
    Matrix ((Fin L → I) × (Fin L → K)) (J × J) ℝ :=
  fun y x => interval A L (fun t => (y.1 t, y.2 t)) x.1 x.2

variable [Fintype K]

theorem slab_reflected (A : I × K → Matrix J J ℝ) (L : ℕ) :
    reflected (fun y => Matrix.of fun a b => slab A L y (a,b)) = (reflected A) ^ L := by
  rw [← reflected_interval A L]
  let e := Equiv.arrowProdEquivProdArrow (Fin L) (fun _ => I) (fun _ => K)
  exact e.symm.sum_comp fun w => interval A L w ⊗ₖ interval A L w

theorem slab_gram (A : I × K → Matrix J J ℝ) (L : ℕ) (a b c d : J) :
    ((slab A L)ᵀ * slab A L) (a,b) (c,d) = ((reflected A) ^ L) (a,c) (b,d) := by
  rw [← slab_reflected A L]
  simp only [reflected, Matrix.sum_apply, kronecker_apply, Matrix.of_apply,
    Matrix.mul_apply, Matrix.transpose_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Time
end
