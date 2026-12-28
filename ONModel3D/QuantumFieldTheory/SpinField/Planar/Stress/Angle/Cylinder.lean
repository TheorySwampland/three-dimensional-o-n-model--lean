module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Finite

/-! The two endpoints of a pinned slab give the standard twist. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open Current (standardCylinder standardCurvature)

def sliceField (D : Finset Site) (z : ℤ) (x : ↥D) : ℝ :=
  if x.val 0 = z then NonGaussian.betaChi else 0

theorem latticeCross_eq_twist (D : Finset Site) (a b : ↥D → ℝ) :
    latticeCross D a b = Current.Twist.cross D a b := rfl

theorem latticeCross_standard (r : ℕ) :
    latticeCross (standardCylinder r) (sliceField (standardCylinder r) r)
      (sliceField (standardCylinder r) (-(r : ℤ))) = standardCurvature r :=
  (Current.Twist.standard_eq r).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
