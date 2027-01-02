module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Program

/-! The occupied sum keeps the price and the exact change of width of
the individual cell insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical Spherical.Projection
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {a θ : Wide} {B α : ℝ}

variable {r A : ℝ} {L : Cell n → Kernel (Cell n) Unit M n} (h : Program a θ B L r A)

include h

theorem Program.total (hr : a.val < θ.val) (hB : 1 ≤ B) :
    Bound a θ (Fintype.card (Cell n)) B (menu L) :=
  menu_bound L hr hB h.test h.charged

theorem Program.natural : Natural a θ (menu L) := by
  intro x y hx hxy hy i w
  rw [menu,menu,Finset.smul_sum,Finset.smul_sum,map_sum]
  exact Finset.sum_congr rfl fun p _ => h.change p x y hx hxy hy i w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
