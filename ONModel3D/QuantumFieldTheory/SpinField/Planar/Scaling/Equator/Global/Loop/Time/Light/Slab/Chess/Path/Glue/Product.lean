module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-! # Joining open transfer paths at a common vertex -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix

variable {I : Type*}

private def pathWeight (K : Matrix I I ℂ) (h : ℕ) (x : Fin (h+1) → I) : ℂ :=
  ∏ d : Fin h, K (x d.castSucc) (x d.succ)

private def firstPart (h k : ℕ) (z : Fin (h+k+1) → I) (i : Fin (h+1)) : I :=
  z ⟨i.val, by omega⟩

private def secondPart (h k : ℕ) (z : Fin (h+k+1) → I) (i : Fin (k+1)) : I :=
  z ⟨h+i.val, by omega⟩

private theorem weight_split (K : Matrix I I ℂ) (h k : ℕ) (z : Fin (h+k+1) → I) :
    pathWeight K (h+k) z = pathWeight K h (firstPart h k z) *
      pathWeight K k (secondPart h k z) := by
  simp only [pathWeight, Fin.prod_univ_add]
  rfl

private theorem first_append (h k : ℕ) (x : Fin h → I) (y : Fin (k+1) → I) :
    firstPart h k (Fin.append (m := h) (n := k+1) x y) =
      Fin.snoc (α := fun _ => I) x (y 0) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [firstPart, Fin.val_last, Fin.snoc_last]
    rw [show (⟨h, by omega⟩ : Fin (h+k+1)) = Fin.natAdd h (0 : Fin (k+1)) by ext; simp]
    exact Fin.append_right x y 0
  · simp only [firstPart, Fin.val_castSucc, Fin.snoc_castSucc]
    rw [show (⟨j.val, by omega⟩ : Fin (h+k+1)) = Fin.castAdd (k+1) j by rfl]
    exact Fin.append_left x y j

private theorem second_append (h k : ℕ) (x : Fin h → I) (y : Fin (k+1) → I) :
    secondPart h k (Fin.append (m := h) (n := k+1) x y) = y :=
  funext fun i => Fin.append_right x y i

variable [Fintype I] [DecidableEq I]

/-- Matrix multiplication sums over the common endpoint and joins the two
open paths without duplicating its edge weights. -/
theorem openPath_mul (K : Matrix I I ℂ) (h k : ℕ)
    (f : (Fin (h+1) → I) → ℂ) (g : (Fin (k+1) → I) → ℂ) :
    openPath K h f * openPath K k g =
      openPath K (h+k) (fun x =>
        f (fun i => x ⟨i.val, by omega⟩) * g (fun j => x ⟨h+j.val, by omega⟩)) := by
  let a (x : Fin (h+1) → I) := pathWeight K h x * f x
  let b (y : Fin (k+1) → I) := pathWeight K k y * g y
  let join (x : Fin h → I) (y : Fin (k+1) → I) := Fin.snoc (α := fun _ => I) x (y 0)
  let F (z : Fin (h+k+1) → I) :=
    Matrix.single (z 0) (z (Fin.last (h+k)))
      (pathWeight K (h+k) z * (f (firstPart h k z) * g (secondPart h k z)))
  change _ = ∑ z, F z
  calc
    _ = ∑ y : Fin (k+1) → I, ∑ x : Fin (h+1) → I,
        Matrix.single (x 0) (x (Fin.last h)) (a x) *
          Matrix.single (y 0) (y (Fin.last k)) (b y) := by
      simp only [openPath, Finset.sum_mul, Finset.mul_sum, a, b, pathWeight]
    _ = ∑ y : Fin (k+1) → I, ∑ x : Fin h → I,
        Matrix.single (join x y 0) (y (Fin.last k)) (a (join x y) * b y) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (h+1) => I)), Fintype.sum_prod_type,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single_of_mem (y 0) (Finset.mem_univ _)]
      · simp only [Fin.snocEquiv_apply, Fin.snoc_last, Matrix.single_mul_single_same, join]
      · intro c _ hc
        simp [hc]
    _ = ∑ z, F z := by
      let H (p : (Fin h → I) × (Fin (k+1) → I)) :=
        Matrix.single (join p.1 p.2 0) (p.2 (Fin.last k)) (a (join p.1 p.2) * b p.2)
      rw [Finset.sum_comm, ← Fintype.sum_prod_type H]
      refine Fintype.sum_equiv (Fin.appendEquiv h (k+1)) _ _ fun ⟨x,y⟩ => ?_
      change Matrix.single (join x y 0) (y (Fin.last k)) (a (join x y) * b y) =
        F (Fin.append (m := h) (n := k+1) x y)
      have hzero : Fin.append (m := h) (n := k+1) x y 0 = join x y 0 :=
        congrFun (first_append h k x y) 0
      have hlast : Fin.append (m := h) (n := k+1) x y (Fin.last (h+k)) = y (Fin.last k) :=
        Fin.append_right x y (Fin.last k)
      simp only [F, weight_split, hzero, hlast, first_append, second_append, a, b, join]
      congr 1
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
