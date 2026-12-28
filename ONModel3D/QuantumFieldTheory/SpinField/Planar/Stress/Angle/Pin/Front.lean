module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Definition

/-! The positive first-coordinate face of a lattice box. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

/-- The face perpendicular to the first axis on its positive side. -/
def front (n : ℕ) : Finset Site := (box n).filter (fun x => x 0 = (n : ℤ))

theorem mem_front {n : ℕ} {x : Site} : x ∈ front n ↔ x ∈ box n ∧ x 0 = (n : ℤ) :=
  Finset.mem_filter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
