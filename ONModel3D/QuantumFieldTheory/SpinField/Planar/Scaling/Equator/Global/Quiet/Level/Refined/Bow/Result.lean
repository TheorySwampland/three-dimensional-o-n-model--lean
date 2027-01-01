module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Assembly.Hinge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Hinge.Joint
import Mathlib.Tactic.Ring

/-! The required countable family of angle comparisons.
The analytic estimates apply at all scales in this family on
the same selected table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

theorem straight_geometry : Assembly.Straight := by
  intro θ d β w l ht hd hp _ hl hf
  refine Hinge.joint ht hd hp hf.lower hf.upper hl ?_
  exact hf.spacing.trans_eq (by ring)

theorem schedule : Requires Priced :=
  schedule_of Contact.target (Assembly.hinges_of straight_geometry)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
