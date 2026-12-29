module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Panel
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-! Open half-time paths and exact pairing of the common cut labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Matrix
open scoped Kronecker Matrix

variable {I J S R : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A half time word with the first and last cut labels kept separate. -/
abbrev Chain (R S : Type) (l : ℕ) := R × (Fin l → S) × R

/-- Internal cut labels act on the intervening layers of the open path. -/
def trail (D : S → Matrix I I ℂ) (V : ℕ → Matrix I I ℂ)
    (l : ℕ) (w : Fin l → S) : Matrix I I ℂ :=
  (List.ofFn (fun t => V t.val * D (w t))).prod * V l

def walk (C : R → Matrix I I ℂ) (D : S → Matrix I I ℂ) (V : ℕ → Matrix I I ℂ)
    {l : ℕ} (w : Chain R S l) : Matrix I I ℂ :=
  C w.1 * trail D V l w.2.1 * C w.2.2

private theorem trail_step (D : S → Matrix I I ℂ) (V : ℕ → Matrix I I ℂ)
    (l : ℕ) (w : Fin (l+1) → S) :
    trail D V (l+1) w = V 0 * D (w 0) * trail D (fun t => V (t+1)) l (fun i => w i.succ) := by
  simp only [trail, List.ofFn_succ, List.prod_cons, Fin.val_zero, Fin.val_succ, mul_assoc]

variable [Fintype S] [Fintype R]

private theorem trail_product (D : S → Matrix I I ℂ) (E : S → Matrix J J ℂ)
    (A : Matrix (I × J) (I × J) ℂ) (hA : ∑ i, D i ⊗ₖ E i = A * A)
    (l : ℕ) (V : ℕ → Matrix I I ℂ) (W : ℕ → Matrix J J ℂ) :
    A * (∑ w : Fin l → S, trail D V l w ⊗ₖ trail E W l w) * A =
    (List.ofFn (fun i : Fin (l+1) => A * (V i.val ⊗ₖ W i.val) * A)).prod := by
  induction l generalizing V W with
  | zero =>
    simp only [Fintype.sum_unique, trail, List.ofFn_zero, List.prod_nil, Matrix.one_mul,
      List.ofFn_succ, List.prod_cons, Fin.val_zero, Matrix.mul_one]
  | succ l ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (l+1) => S)).sum_comp, Fintype.sum_prod_type]
    let V' (t : ℕ) := V (t+1)
    let W' (t : ℕ) := W (t+1)
    let B := ∑ w : Fin l → S, trail D V' l w ⊗ₖ trail E W' l w
    have h : (∑ i, ∑ w : Fin l → S, trail D V (l+1) (Fin.cons i w) ⊗ₖ
        trail E W (l+1) (Fin.cons i w)) = (V 0 ⊗ₖ W 0) * (A * A) * B := by
      rw [← hA, Matrix.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      simp only [trail_step, Fin.cons_zero, Fin.cons_succ, mul_kronecker_mul,
        V', W']
    simp only [Fin.consEquiv_apply]
    rw [h]
    have hh := ih V' W'
    rw [List.ofFn_succ, List.prod_cons]
    simp only [Fin.val_zero, Fin.val_succ]
    rw [← hh]
    simp only [B, V', W', mul_assoc]

/-- Join a pair of paths along every cut label. Each interior label
supplies two adjacent half weights. -/
theorem walk_product (C : R → Matrix I I ℂ) (D : S → Matrix I I ℂ)
    (E : R → Matrix J J ℂ) (F : S → Matrix J J ℂ)
    (A : Matrix (I × J) (I × J) ℂ)
    (hC : ∑ i, C i ⊗ₖ E i = A) (hD : ∑ i, D i ⊗ₖ F i = A * A)
    (l : ℕ) (V : ℕ → Matrix I I ℂ) (W : ℕ → Matrix J J ℂ) :
    (∑ w : Chain R S l, walk C D V w ⊗ₖ walk E F W w) =
    (List.ofFn (fun i : Fin (l+1) => A * (V i.val ⊗ₖ W i.val) * A)).prod := by
  rw [← trail_product D F A hD l V W, ← hC, Matrix.sum_mul, Matrix.sum_mul,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Matrix.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp only [walk, mul_kronecker_mul]

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
