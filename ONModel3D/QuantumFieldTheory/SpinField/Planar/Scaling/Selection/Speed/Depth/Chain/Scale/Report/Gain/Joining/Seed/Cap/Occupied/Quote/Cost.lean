module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Registered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Raw.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the central inverse and chart slice to price the analytic family before choosing its observation frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote

open Network Network.Flow Network.Flow.Mark
open Spherical.Mixed.Magnetic (mark mark_pos)
open Spherical.Mixed.Pocket (surface)
open Spherical.Projection.Registration
open Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension (itemBudget Admissible)
open Critical
open Acceleration.Start.Realization.Raw (central)
open scoped Classical

variable {κ : Type} {F : Frame κ} {o : F.Tables}


variable [Fintype κ]
    (l : Grade.Gain F o) (b : Book κ) (Q : FieldLaw 2) (Δ C A : ℝ)

def cost :=
  max (max 1 C) (itemBudget l b (chosen F b) (F.slice l.sheet (chosen F b).width)
    (central F Q Δ) Δ (loss F) 24)

theorem cost_one : 1 ≤ cost l b Q Δ C := (le_max_left ..).trans (le_max_left ..)

theorem cost_le : C ≤ cost l b Q Δ C := (le_max_right ..).trans (le_max_left ..)

structure Ready (η : Wide) (M : Model F) : Prop where
  guard : M.guard = 16 * (A*F.period)
  radius : M.radius = 24
  loss_small : M.loss ≤ 1/327680
  width_small : η.val ≤ 1/100
  mark_eq : M.mark = mark l η
  affordable : 1 ≤ M.cost
  enough : C ≤ M.cost
  geometry : Arm.Geometry M (4*M.radius)
  small : M.loss * Arm.width F M.radius ≤ 1
  admissible : Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension.Admissible l b η (F.slice l.sheet η.width) (central F Q Δ) Δ M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote
end
