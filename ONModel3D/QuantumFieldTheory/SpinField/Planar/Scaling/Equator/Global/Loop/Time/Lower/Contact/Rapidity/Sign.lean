module

public import ONModel3D.Definition

/-! Signed displacements of a lattice correlation. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity

def signed (e : Bool) (v : Site) : Site := if e then -v else v

@[simp] theorem signed_false (v : Site) : signed false v = v := rfl

@[simp] theorem signed_true (v : Site) : signed true v = -v := rfl

theorem signed_neg (e : Bool) (v : Site) : signed e (-v) = -signed e v := by
  cases e <;> rfl

theorem signed_add (e : Bool) (v w : Site) : signed e (v+w) = signed e v + signed e w := by
  cases e <;> simp [signed, add_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity
