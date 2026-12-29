module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around.Path.Perm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Basic

/-! # Simultaneous translation of the vertices of an angled path -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt

open Matrix

variable (n : ℕ) (L b : ℕ+)

/-- The real angled half-step kernel acting over the complex numbers. -/
noncomputable abbrev halfMap := (half n L b).map Complex.ofRealHom

theorem halfMap_rot (k : ℤ) (x y : Layer n L b) :
    halfMap n L b (rot n L b k x) (rot n L b k y) = halfMap n L b x y :=
  congrArg Complex.ofReal (half_rot n L b k x y)

theorem halfMap_turn (x y : Layer n L b) :
    halfMap n L b x y = halfMap n L b (rot n L b 1 y) x :=
  congrArg Complex.ofReal (half_turn n L b x y)

theorem halfMap_star (x y : Layer n L b) :
    star (halfMap n L b x y) = halfMap n L b x y := by
  change star ((half n L b x y : ℝ) : ℂ) = _
  simp

/-- Left translation of the endpoints can be moved to the right by undoing
the translation on every vertex supplied to the path observable. -/
theorem perm_openPath (k : ℤ) (h : ℕ) (f : (Fin (h+1) → Layer n L b) → ℂ) :
    perm n L b k * Chess.openPath (halfMap n L b) h f =
      Chess.openPath (halfMap n L b) h (fun z => f (fun i => rot n L b (-k) (z i))) *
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt
end
