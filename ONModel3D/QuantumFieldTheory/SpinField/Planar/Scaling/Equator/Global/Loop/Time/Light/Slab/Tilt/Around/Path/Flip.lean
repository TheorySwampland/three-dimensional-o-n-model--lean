module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around.Path.Relabel
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! # Reflecting an angled transfer path -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt

open Matrix

variable (n : ℕ) (L b : ℕ+) (h : ℕ)

/-- Reverse a path and compensate for the one-site longitudinal shift of
the angled transfer at each reversed step. -/
def flip (f : (Fin (h+1) → Layer n L b) → ℂ) (z : Fin (h+1) → Layer n L b) : ℂ :=
  star (f (fun i => rot n L b ((h : ℤ) - (i.val : ℤ)) (z i.rev)))

private def reverseRotate : (Fin (h+1) → Layer n L b) ≃ (Fin (h+1) → Layer n L b) where
  toFun z i := rot n L b (i.rev.val : ℤ) (z i.rev)
  invFun p j := rot n L b (-(j.val : ℤ)) (p j.rev)
  left_inv z := by
    funext i
    simp only [Fin.rev_rev, rot_add, neg_add_cancel, rot_zero]
  right_inv p := by
    funext i
    simp only [Fin.rev_rev, rot_add, add_neg_cancel, rot_zero]

private theorem reverseRotate_apply (z : Fin (h+1) → Layer n L b) (i : Fin (h+1)) :
    reverseRotate n L b h z i = rot n L b (i.rev.val : ℤ) (z i.rev) :=
  rfl

private theorem flip_eq (f : (Fin (h+1) → Layer n L b) → ℂ) (z : Fin (h+1) → Layer n L b) :
    flip n L b h f z = star (f (reverseRotate n L b h z)) := by
  have hi (i : Fin (h+1)) : ((i.rev.val : ℕ) : ℤ) = (h : ℤ) - i.val := by
    rw [Fin.val_rev]
    omega
  unfold flip
  apply congrArg (fun p => star (f p))
  funext i
  rw [reverseRotate_apply, hi]

private theorem reverse_weight (z : Fin (h+1) → Layer n L b) :
    (∏ d : Fin h, halfMap n L b (reverseRotate n L b h z d.castSucc)
      (reverseRotate n L b h z d.succ)) =
      ∏ d : Fin h, halfMap n L b (z d.castSucc) (z d.succ) := by
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  simp only [reverseRotate_apply, Fin.rev_castSucc, Fin.rev_succ, Fin.val_succ,
    Fin.val_castSucc, Nat.cast_succ, Fin.revPerm_apply]
  let k : ℤ := i.rev.val
  change halfMap n L b (rot n L b (k+1) (z i.rev.succ)) (rot n L b k (z i.rev.castSucc)) =
    halfMap n L b (z i.rev.castSucc) (z i.rev.succ)
  calc
    _ = halfMap n L b (rot n L b (1+k) (z i.rev.castSucc)) (rot n L b (k+1) (z i.rev.succ)) := by
      have hturn := halfMap_turn n L b (rot n L b (k+1) (z i.rev.succ))
        (rot n L b k (z i.rev.castSucc))
      rw [rot_add] at hturn
      exact hturn
    _ = _ := by rw [add_comm (1 : ℤ) k, halfMap_rot]

/-- Taking the adjoint reflects the observable and leaves a longitudinal
rotation at the final endpoint. -/
theorem openPath_flip (f : (Fin (h+1) → Layer n L b) → ℂ) :
    (Chess.openPath (halfMap n L b) h f)ᴴ =
      Chess.openPath (halfMap n L b) h (flip n L b h f) * perm n L b (-(h : ℤ)) := by
  ext x y
  rw [mul_perm_apply]
  change star (Chess.openPath (halfMap n L b) h f y x) =
    Chess.openPath (halfMap n L b) h (flip n L b h f) x (rot n L b (-(h : ℤ)) y)
  rw [Chess.openPath_apply, Chess.openPath_apply, star_sum]
  symm
  refine Fintype.sum_equiv (reverseRotate n L b h) _ _ fun z => ?_
  have hfirst : reverseRotate n L b h z 0 = rot n L b (h : ℤ) (z (Fin.last h)) := by
    simp only [reverseRotate_apply, Fin.rev_zero, Fin.val_last]
  have hlast : reverseRotate n L b h z (Fin.last h) = z 0 := by
    simp only [reverseRotate_apply, Fin.rev_last, Fin.val_zero, Nat.cast_zero, rot_zero]
  have heq : (reverseRotate n L b h z 0 = y ∧ reverseRotate n L b h z (Fin.last h) = x) ↔
      (z 0 = x ∧ z (Fin.last h) = rot n L b (-(h : ℤ)) y) := by
    rw [hfirst, hlast, ← rot_symm, (rot n L b (h : ℤ)).eq_symm_apply]
    exact and_comm
  simp only [heq, flip_eq, reverse_weight]
  split <;> simp only [star_mul, star_prod, halfMap_star, mul_comm, star_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt
end
