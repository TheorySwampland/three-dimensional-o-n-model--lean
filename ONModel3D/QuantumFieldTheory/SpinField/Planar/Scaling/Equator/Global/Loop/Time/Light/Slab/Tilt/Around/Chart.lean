module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Matrix

/-! # Coordinates of the periodic lattice in angled layers -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt

open StatisticalMechanics.Cylinder
open High (Torus)

/-- The angle coordinate of a site is its time plus its first spatial coordinate.
The longitudinal variable in an angled layer is minus the original time. -/
def aroundSite (L m b : ℕ+) (hm : m.val ∣ L.val) :
    ZMod m.val × Fin L.val × Fin b.val ≃ Torus L m b where
  toFun p :=
    (-ZMod.finEquiv L.val p.2.1,
      p.1 + ZMod.castHom hm (ZMod m.val) (ZMod.finEquiv L.val p.2.1),
      ZMod.finEquiv b.val p.2.2)
  invFun p :=
    (p.2.1 - ZMod.castHom hm (ZMod m.val) (-p.1),
      (ZMod.finEquiv L.val).symm (-p.1),
      (ZMod.finEquiv b.val).symm p.2.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Read an ordinary torus field as a periodic sequence of angled layers. -/
def around (n : ℕ) (L m b : ℕ+) (hm : m.val ∣ L.val) :
    (Torus L m b → Angular.Bits n) ≃ (ZMod m.val → Layer n L b) :=
  (((aroundSite L m b hm).symm.arrowCongr (Equiv.refl (Angular.Bits n))).trans
    (Equiv.curry _ _ _)).trans (Equiv.piCongrRight fun _ => Equiv.curry _ _ _)

variable (L m b : ℕ+) (hm : m.val ∣ L.val)

private theorem finEquiv_cast (l : ℕ) [NeZero l] (j : Fin l) :
    ZMod.finEquiv l j = (j.val : ZMod l) := by
  have h : (ZMod.finEquiv l j).val = j.val := by
    cases l with
    | zero => exact j.elim0
    | succ l => rfl
  rw [← h, ZMod.natCast_zmod_val]

theorem around_apply (n : ℕ) (u : Torus L m b → Angular.Bits n)
    (i : ZMod m.val) (j : Fin L.val) (z : Fin b.val) :
    around n L m b hm u i j z = u (-(j.val : ZMod L.val), i + j.val, z.val) := by
  change u (aroundSite L m b hm (i,j,z)) = _
  simp only [aroundSite, Equiv.coe_fn_mk, finEquiv_cast, map_natCast]

theorem around_site_east (i : ZMod m.val) (j : Fin L.val) (z : Fin b.val) :
    aroundSite L m b hm (i+1,j,z) =
      ((aroundSite L m b hm (i,j,z)).1, (aroundSite L m b hm (i,j,z)).2.1+1,
        (aroundSite L m b hm (i,j,z)).2.2) := by
  simp [aroundSite, add_right_comm]

theorem around_site_north (i : ZMod m.val) (j : Fin L.val) (z : Fin b.val) :
    aroundSite L m b hm (i,j,z+1) =
      ((aroundSite L m b hm (i,j,z)).1, (aroundSite L m b hm (i,j,z)).2.1,
        (aroundSite L m b hm (i,j,z)).2.2+1) := by
  simp [aroundSite]

theorem around_site_time (i : ZMod m.val) (j : Fin L.val) (z : Fin b.val) :
    aroundSite L m b hm (i+1,j-1,z) =
      ((aroundSite L m b hm (i,j,z)).1+1, (aroundSite L m b hm (i,j,z)).2.1,
        (aroundSite L m b hm (i,j,z)).2.2) := by
  simp only [aroundSite, Equiv.coe_fn_mk, map_sub, map_one, Prod.mk.injEq, and_true]
  constructor <;> abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt
end
