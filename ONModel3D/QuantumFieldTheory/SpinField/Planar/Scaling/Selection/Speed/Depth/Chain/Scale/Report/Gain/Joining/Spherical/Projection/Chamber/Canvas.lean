module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Sector.Section

/-! Apply a single signed section on every support. A contractive
left inverse and a contractive inclusion give the exact norm on the canvas. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open scoped Classical
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] {E W G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : Canvas X) (d : Canvas Y)

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

abbrev Body (c : Canvas X) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ↥(c.space ℝ (fun _ => E))

def each (f : E →L[ℝ] W) : Body c E →L[ℝ] Body c W :=
  c.act ℝ ℝ (fun _ => f)

omit [Fintype X] in
theorem each_at (f : E →L[ℝ] W) (x : Body c E) {i : Finset X} (hi : i ∈ c.live) :
    c.atSet ℝ (fun _ => W) i (each c f x) = f (c.atSet ℝ (fun _ => E) i x) :=
  c.read_act ℝ ℝ (fun _ => f) x i hi

omit [Fintype X] in
theorem each_on (f : E →L[ℝ] W) (i : Finset X) (y : E) :
    each c f (c.inject ℝ (fun _ => E) i y) = c.inject ℝ (fun _ => W) i (f y) :=
  c.send_act ℝ ℝ (fun _ => f) i y

theorem each_cost (f : E →L[ℝ] W) (hf : ∀ y, ‖f y‖ ≤ ‖y‖) (x : Body c E) :
    ‖each c f x‖ ≤ ‖x‖ := by
  have hh : ‖f‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun y => (hf y).trans_eq (one_mul _).symm
  have hb : ‖each c f‖ ≤ 1 := c.norm_act ℝ ℝ (fun _ => f) zero_le_one (fun _ _ => hh)
  exact ((each c f).le_of_opNorm_le hb _).trans_eq (one_mul _)

def lift (a : Projection.Section E W) : Projection.Section (Body c E) (Body c W) where
  push := each c a.push
  pull := each c a.pull
  identity x := c.retract_act ℝ ℝ (fun _ => a.push) (fun _ => a.pull)
    (fun _ _ => a.identity) x

theorem lift_norm (a : Projection.Section E W) (hp : ∀ x, ‖a.push x‖ = ‖x‖)
    (hq : ∀ x, ‖a.pull x‖ ≤ ‖x‖) (x : Body c W) :
    ‖(lift c a).push x‖ = ‖x‖ := by
  refine le_antisymm (each_cost c a.push (fun y => (hp y).le) x) ?_
  have ht : ‖(lift c a).pull ((lift c a).push x)‖ ≤ ‖(lift c a).push x‖ :=
    each_cost c a.pull hq _
  rwa [(lift c a).identity] at ht

def reduce (a : Projection.Section E W) (A : Body c E →L[ℝ] Body d E) (z : ℝ) :=
  z • ((lift d a).pull.comp (A.comp (lift c a).push))

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
