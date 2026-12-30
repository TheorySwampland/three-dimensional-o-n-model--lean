module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around.Path.Flip
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around.Path.Flip
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Reflect an angled thermal path, retaining the translation of
its final endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Tilt (rot rot_add rot_symm rot_zero perm mul_perm_apply flip
  flip_eq reverseRotate reverseRotate_apply)
open Matrix

variable (β : Length.Band) (n : ℕ) (L b : ℕ+) (h : ℕ)

private theorem reverse_weight (z : Fin (h+1) → Layer n L b) :
    (∏ d : Fin h, halfMap β n L b (reverseRotate n L b h z d.castSucc)
      (reverseRotate n L b h z d.succ)) =
      ∏ d : Fin h, halfMap β n L b (z d.castSucc) (z d.succ) := by
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  simp only [reverseRotate_apply, Fin.rev_castSucc, Fin.rev_succ, Fin.val_succ,
    Fin.val_castSucc, Nat.cast_succ, Fin.revPerm_apply]
  let k : ℤ := i.rev.val
  change halfMap β n L b (rot n L b (k+1) (z i.rev.succ)) (rot n L b k (z i.rev.castSucc)) =
    halfMap β n L b (z i.rev.castSucc) (z i.rev.succ)
  calc
    _ = halfMap β n L b (rot n L b (1+k) (z i.rev.castSucc)) (rot n L b (k+1) (z i.rev.succ)) := by
      have hturn := halfMap_turn β n L b (rot n L b (k+1) (z i.rev.succ))
        (rot n L b k (z i.rev.castSucc))
      rw [rot_add] at hturn
      exact hturn
    _ = _ := by rw [add_comm (1 : ℤ) k, halfMap_rot]

/-- Taking the adjoint reflects the observable and leaves a longitudinal
rotation at the final endpoint. -/
theorem openPath_flip (f : (Fin (h+1) → Layer n L b) → ℂ) :
    (Chess.openPath (halfMap β n L b) h f)ᴴ =
      Chess.openPath (halfMap β n L b) h (flip n L b h f) * perm n L b (-(h : ℤ)) := by
  ext x y
  rw [mul_perm_apply]
  change star (Chess.openPath (halfMap β n L b) h f y x) =
    Chess.openPath (halfMap β n L b) h (flip n L b h f) x (rot n L b (-(h : ℤ)) y)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt
end
