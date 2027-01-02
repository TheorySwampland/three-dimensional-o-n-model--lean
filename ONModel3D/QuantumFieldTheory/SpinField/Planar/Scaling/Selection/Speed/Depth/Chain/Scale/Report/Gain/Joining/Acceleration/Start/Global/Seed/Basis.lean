module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Independent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Packed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Unmarked
import Mathlib.Tactic.Linarith

/-! At the normalized base point compare the elected pole to the north pole used by the physical columns, with the original inverse left unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Projection.Registration
open Spherical.Projection.Registration.Arm (Anchor)
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (Mass Local)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology
open Filter Finset

variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {δ K u s : ℝ} {θ : Wide} (ht : M.loss ≤ θ.val)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000


open Equator.Rigid (normalizedKernel)
open Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Spherical.Mixed
open Spherical.Mixed.Graph
open Spherical.Mixed.Magnetic

variable [Fintype κ] {Q : FieldLaw 2} {Δ : ℝ} (sp : Spectrum Q Δ)
    (b : Book κ) (D : Module.End ℝ (κ → ℝ)) (hf : Fit F)
    {g : Graph} (hv : M.Valid Cell.center (1/(n:ℝ)) (univ : Finset (Cell n)) g)
    (hm : M.radius*(1/(n:ℝ)) ≤ 1) (hc : Patch.Cut.OpenAt M Atlas.north g)

local notation "L" => Grade.law (normalizedKernel Q) Δ
local notation "z" => Graph.chosen M.guard F.ratio.val g
local notation "p₀" => kinds g.word

include hf hv hm hc sp

theorem north :
    g.value z b (L) D F = g.value Atlas.north b (L) D F := by
  have hl := (Graph.span hf M.spacing).1
  have hh : 32 ≤ M.guard := by linarith only [hl,Book.bound hf]
  have hu (i) : M.guard*g.finalScale F.ratio.val i ≤ 1 := by
    obtain ⟨j,_,hj⟩ := hv.2.2.2.2 i
    exact (le_add_of_nonneg_left dist_nonneg).trans (hj.trans hm)
  have hr := hv.2.1.chosen_clear (show 2 ≤ M.guard by linarith only [hh]) F.ratio_ge hu
  have hz := Graph.chosen_norm M.guard F.ratio.val g
  have he := Spherical.Mixed.Magnetic.agree sp.system.geometry.conformal hz Atlas.north_norm
  have ho := hv.2.1.schedule hc hr hl hf.one F.ratio_ge Atlas.north_norm hz
  have hi := hv.2.2.1
  have hu' := carry_program b D F hz he
    (v := fun i => g.pole (pick (chained (p₀)) i))
    (a := draw (p₀) g.word.2)
    (fun _ => g.unit _) (placed_leg hz hr hc hi hh F.ratio_ge)
    (placed_wall hr hi hh F.ratio_ge) (placed_wall hc hi hh F.ratio_ge) ho
  rw [as_fixed,as_fixed]
  exact hu'.value he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
