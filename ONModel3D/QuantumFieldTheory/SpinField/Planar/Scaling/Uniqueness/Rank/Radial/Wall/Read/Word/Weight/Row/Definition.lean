module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Grid

/-! The finite site measure of a reading window in rescaled coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical QFTInfra.Foundation

def boxAt (s a : Spacing) (J : ℝ) := box ⌈J*s.val/a.val⌉₊

def unitWeight (s a : Spacing) (J : ℝ) (_ : ↥(boxAt s a J)) : ℝ :=
  (a.val/s.val)^3/(2*J+3)^3

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
