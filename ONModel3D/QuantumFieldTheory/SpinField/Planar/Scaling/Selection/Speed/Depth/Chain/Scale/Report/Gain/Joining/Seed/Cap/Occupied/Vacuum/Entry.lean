module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Regroup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Inject
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Fee

/-! Enter an already measured graph on its actual connected support. The stored coordinate retains the full value before either exterior functional is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum

open Finset Network.Flow
open Spherical
open Spherical.Atlas (Cell)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Coupling (compatible)
open Spherical.Mixed (Graph)
open Spherical.Pressure
open Spherical.Pressure.Geometry (active)
open Spherical.Pressure.Convolution (Carried lift)
open Spherical.Pressure.Grid.Actual (enter enter_mem enter_read enter_bound)
open Letter.Period.Magnetic (N)
open Slot (Mass)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F} {u r : ℝ}
    {n : ℕ} {A : ℝ}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {i : Finset (Cell n)}
    (S : U →L[ℝ] Mass F' u) (P : Finset (Cell n) → N Graph →L[ℝ] U)
    (ha : 0 ≤ A) (b : ℕ) (p : ℝ) (k : ℕ)
    (f : Finset (Cell n) → N Graph)

local notation "W" => Spherical.Projection.Carrier.Common (Mass F' u)
local notation "fee₀" => Spherical.Projection.Price.weight b p (4*k)
local notation "G₀" => Grid.Record.coordinate
local notation "θ" => (1/(n:ℝ))

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

def entry : Grid.Body n ha (W) :=
  ∑ i ∈ active n A ha, Grid.put ha i (enter S P i ((fee₀) i.card • f i))

local notation "U₀" => entry S P ha b p k f

theorem coordinate (hi : i ∈ active n A ha) :
    G₀ i (U₀) = enter S P i ((fee₀) i.card • f i) :=
  (Grid.canvas n ha).extract ℝ (fun _ => W)
    (fun j => enter S P j ((fee₀) j.card • f j)) hi

theorem legal {a δ : ℝ} {η : Wide} {ρ : Critical.Spacing}
    (hi : i ∈ active n A ha) (hf : Carried (M.Valid Cell.center θ i) (f i)) :
    G₀ i (U₀) ∈ compatible M a δ η ρ S P i := by
  rw [coordinate S P ha b p k f hi]
  exact enter_mem S P (hf.smul _)

theorem at_entry (M : Model F) (r : ℝ) (hn : 0 < n) (hb : 1 ≤ b)
    (hi : i ∈ active n A ha) :
    Grid.Reading.unscale M r hn b p k i (G₀ i (U₀)) =
      lift M (Grid.Reading.step_pos hn) r (f i) := by
  have h₀ := Spherical.Projection.Carrier.positive
    (by exact_mod_cast hb : 1 ≤ (b:ℝ)) p k i.card
  rw [coordinate S P ha b p k f hi,Grid.Reading.unscale,LinearMap.smul_apply,LinearMap.comp_apply]
  change _ • lift M (Grid.Reading.step_pos hn) r (Spherical.Projection.Carrier.total (enter S P i _)) = _
  rw [enter_read,map_smul,inv_smul_smul₀ h₀.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
