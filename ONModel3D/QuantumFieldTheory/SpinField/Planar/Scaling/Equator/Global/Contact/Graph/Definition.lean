module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Definition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A circular face, the corresponding tube face, and their join. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Graph

open Set

def arc (R x : ℝ) := Real.sqrt (R^2-x^2)

def roof (R v x : ℝ) := arc R (max 0 (x-v*R))

def patch (R v d x : ℝ) := if d*R ≤ x then roof R v x else arc R x

def center (R d : ℝ) : ℂ := ⟨d*R,arc R (d*R)⟩

def width (R d : ℝ) := d*R/128

theorem measurable_arc (R : ℝ) : Measurable (arc R) := by unfold arc; fun_prop

theorem measurable_roof (R v : ℝ) : Measurable (roof R v) := by
  exact (measurable_arc R).comp (measurable_const.max (measurable_id.sub measurable_const))

theorem measurable_patch (R v d : ℝ) : Measurable (patch R v d) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) (measurable_roof R v) (measurable_arc R)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Graph
end
