module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry.Class
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Measure

/-! Store the averaged graph residual with exactly the inverse factor of
the physical support reader. This correction stays on the compatible fiber. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry

open Finset Network.Flow
open Atlas (Cell)
open Spherical.Projection
open Registration (Model)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Grid.Orbit (mirror mirror_twice)
open Pressure.Convolution (Carried lift reversal reversal_lift)
open Reflected (reflect)
open Polarity (neg)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F} {u s r δ B : ℝ}
    {n : ℕ} {A : ℝ}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {i : Finset (Cell n)}
    (T : U →L[ℝ] U) (f : Finset (Cell n) → (Cell n → U) → N Graph)

set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 150000

local notation "turn" => Orientation.low n U
local notation "σ" => Projection.bundle (fun _ : Cell n => T)
local notation "X" => (Cell n → U)
local notation "θ" => (1/(n:ℝ))

open Pressure.Geometry (active)
open Grid.Orbit (mirror_live mirror_card spatial spatial_at)
open Slot (Mass)
open Grid.Actual (enter enter_read enter_mem enter_turn enter_spin)
open Chamber (each each_at)
open Coupling (spin compatible Natural)

variable (S : U →L[ℝ] Mass F' u) (P : Finset (Cell n) → N Graph →L[ℝ] U)
    (ha : 0 ≤ A) (b : ℕ) (p : ℝ) (k : ℕ)
local notation "W" => Spherical.Projection.Carrier.Common (Mass F' u)
local notation "fee₀" => Price.weight b p (4*k)

def store (x : X) : Body n ha (W) :=
  ∑ i ∈ active n A ha, put ha i (enter S P i ((fee₀) i.card • average T f i x))

local notation "V₀" => store T f S P ha b p k

theorem coordinate (hi : i ∈ active n A ha) (x : X) :
    Record.coordinate i ((V₀) x) = enter S P i ((fee₀) i.card • average T f i x) :=
  (canvas n ha).extract ℝ (fun _ => W) (fun j =>
    enter S P j ((fee₀) j.card • average T f j x)) hi

theorem legal {a : ℝ} {η : Wide} {ρ : Critical.Spacing}
    (h : ∀ j ∈ active n A ha, ∀ x, Carried (M.Valid Cell.center θ j) (f j x))
    (hi : i ∈ active n A ha) (x : X) :
    Record.coordinate i ((V₀) x) ∈ compatible M a δ η ρ S P i := by
  rw [coordinate T f S P ha b p k hi]
  exact enter_mem S P ((supported T f (h i hi) (h _ (mirror_live hi))).smul _)

variable (nat : Natural S P)

include nat

theorem internal (ht : Function.Involutive T) (x : X) :
    each (canvas n ha) (spin (F' := F') (u := u)).toContinuousLinearEquiv.toContinuousLinearMap
      ((V₀) x) = (V₀) ((σ) x) := by
  refine (canvas n ha).equal ℝ (fun _ => W) fun j hj => ?_
  rw [each_at _ _ _ hj]
  change spin (Record.coordinate j ((V₀) x)) = Record.coordinate j ((V₀) ((σ) x))
  rw [coordinate T f S P ha b p k hj,coordinate T f S P ha b p k hj,
    enter_spin S P nat,map_smul,spin_average T f ht]

theorem spatial_symmetry (x : X) :
    (spatial n ha (Mass F' u)).isometry ((V₀) x) = (V₀) ((turn) x) := by
  refine (canvas n ha).equal ℝ (fun _ => W) fun j hj => ?_
  refine (spatial_at ((V₀) x) hj).trans ?_
  change Reflected.change Reflected.action (Record.coordinate (mirror j) ((V₀) x)) =
    Record.coordinate j ((V₀) ((turn) x))
  rw [coordinate T f S P ha b p k (mirror_live hj),coordinate T f S P ha b p k hj,
    enter_turn S P nat,mirror_twice,mirror_card,map_smul,turn_average]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry
end
