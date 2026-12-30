module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around.Path.Perm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Basic

/-! Move longitudinal translations through thermal paths and
compare even powers with the positive transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Tilt (rot rot_add rot_symm rot_zero perm perm_add perm_zero
  perm_pow perm_unitary perm_mul_apply mul_perm_apply)
open Matrix
open scoped Matrix.Norms.L2Operator

variable (β : Length.Band) (n : ℕ) (L b : ℕ+)

/-- Left translation of the endpoints can be moved to the right by undoing
the translation on every vertex supplied to the path observable. -/
theorem perm_openPath (k : ℤ) (h : ℕ) (f : (Fin (h+1) → Layer n L b) → ℂ) :
    perm n L b k * Chess.openPath (halfMap β n L b) h f =
      Chess.openPath (halfMap β n L b) h (fun z => f (fun i => rot n L b (-k) (z i))) *
        perm n L b k := by
  ext x y
  rw [perm_mul_apply, mul_perm_apply, Chess.openPath_apply, Chess.openPath_apply]
  let e : (Fin (h+1) → Layer n L b) ≃ (Fin (h+1) → Layer n L b) :=
    Equiv.piCongrRight fun _ => rot n L b k
  refine Fintype.sum_equiv e _ _ fun p => ?_
  have hleft : p 0 = rot n L b (-k) x ↔ rot n L b k (p 0) = x := by
    rw [← rot_symm]
    exact (rot n L b k).eq_symm_apply
  have hright : p (Fin.last h) = y ↔
      rot n L b k (p (Fin.last h)) = rot n L b k y :=
    (rot n L b k).injective.eq_iff.symm
  simp only [e, Equiv.piCongrRight_apply, Pi.map_apply, ← hleft, ← hright, halfMap_rot,
    rot_add, neg_add_cancel, rot_zero]

theorem halfMap_commute_perm (k : ℤ) : Commute (halfMap β n L b) (perm n L b k) := by
  show halfMap β n L b * perm n L b k = perm n L b k * halfMap β n L b
  ext x y
  rw [mul_perm_apply, perm_mul_apply, ← halfMap_rot β n L b k (rot n L b (-k) x) y,
    rot_add, add_neg_cancel, rot_zero]

theorem halfMap_sq : halfMap β n L b ^ 2 = transfer β n L b * perm n L b 1 := by
  ext x y
  rw [mul_perm_apply]
  exact half_sq_apply β n L b x y

theorem transfer_commute_perm (k : ℤ) : Commute (transfer β n L b) (perm n L b k) := by
  have htransfer : transfer β n L b = halfMap β n L b ^ 2 * perm n L b (-1) := by
    rw [halfMap_sq, mul_assoc, ← perm_add, add_neg_cancel, perm_zero, mul_one]
  have hperm : Commute (perm n L b (-1)) (perm n L b k) := by
    show perm n L b (-1) * perm n L b k = perm n L b k * perm n L b (-1)
    rw [← perm_add, ← perm_add, add_comm (-1 : ℤ) k]
  rw [htransfer]
  exact ((halfMap_commute_perm β n L b k).pow_left 2).mul_left hperm

/-- Each two half-steps supply one positive transfer and one longitudinal
translation. -/
theorem halfMap_even_pow (d : ℕ) :
    halfMap β n L b ^ (2*d) = transfer β n L b ^ d * perm n L b (d : ℤ) := by
  rw [pow_mul, halfMap_sq, (transfer_commute_perm β n L b 1).mul_pow, perm_pow]

theorem halfMap_even_norm (d : ℕ) :
    ‖halfMap β n L b ^ (2*d)‖ = ‖transfer β n L b ^ d‖ := by
  rw [halfMap_even_pow]
  exact CStarRing.norm_mul_mem_unitary _ (perm_unitary n L b (d : ℤ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt
end
