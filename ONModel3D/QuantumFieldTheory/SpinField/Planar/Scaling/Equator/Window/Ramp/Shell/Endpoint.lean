module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Plan
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The same fixed choice of mesh and cost works at all rectangle
counts. Only the scale threshold in the resulting rate depends on
the requested count. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Origin

open Stress.Fixed.Construction.Displacement

variable {ν : Channel.State} (o : Origin ν)

theorem panel (ha : o.a.raw o.growth.free o.C o.d) : PanelStep o.growth.free := by
  intro m
  obtain ⟨d,hd,hp⟩ := o.plans ha m
  exact o.cover.steps o.calibration ⟨d,4,2,zero_le_two,o.cost.trans hd,hp⟩

theorem nine (ha : o.a.raw o.growth.free o.C o.d) : NineStep o.growth.free :=
  (o.panel ha).nine

theorem singleBox (ha : o.a.raw o.growth.free o.C o.d) : Report.SingleBox ν :=
  (o.nine ha).single_of_twist Current.bounded_twist

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Origin
