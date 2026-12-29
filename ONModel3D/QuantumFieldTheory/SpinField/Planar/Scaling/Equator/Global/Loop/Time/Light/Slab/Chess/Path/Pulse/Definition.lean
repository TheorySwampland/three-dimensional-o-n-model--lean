module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Sample.Basic

/-! # Signed probes on marked transfer paths -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

variable {I : Type*}

/-- One mark is displaced by twice the signed sample index, and the other stays fixed. -/
def pulse (h p : ℕ) (F G : I → I → ℂ) (j : ℤ) (x : Fin (h+1) → I) : ℂ :=
  atStep h F ((p : ℤ)-2*j).toNat x * atStep h G p x

/-- Apply the signed frequency weights to the path samples. -/
def probe (odd : Bool) (m h p : ℕ) (F G : I → I → ℂ) (x : Fin (h+1) → I) : ℂ :=
  Frequency.signed odd m (fun j => pulse h p F G j x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
