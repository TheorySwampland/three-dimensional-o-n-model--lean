module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Side

/-! The cubic torus of double side reduces to the original torus
coordinate by coordinate. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Grid

open StatisticalMechanics
open PhaseDiagram.Threshold (Side Cube project)

def twice (L : Side) : Side :=
  ⟨2*L.val,⟨⟨L.val,by omega⟩,by have := L.property.2; omega⟩⟩

def drop (L : Side) : Cube (twice L) →+ Cube L where
  toFun x i := ZMod.castHom (Nat.dvd_mul_left L.val 2) (ZMod L.val) (x i)
  map_zero' := by
    funext i
    exact map_zero _
  map_add' x y := by
    funext i
    exact map_add _ (x i) (y i)

theorem drop_project (L : Side) (x : Site) :
    drop L (project (twice L) x) = project L x := by
  funext i
  exact map_intCast (ZMod.castHom (Nat.dvd_mul_left L.val 2) (ZMod L.val)) (x i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Grid
end
