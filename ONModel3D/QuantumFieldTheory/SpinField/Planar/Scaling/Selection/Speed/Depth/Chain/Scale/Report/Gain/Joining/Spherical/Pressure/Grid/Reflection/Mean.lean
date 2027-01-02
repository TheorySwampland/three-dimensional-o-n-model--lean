module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance.Tower

/-! Averaging the two representations preserves each actual coordinate in
the algebra. This identity holds before any choice of a second observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection

open Finset Atlas Pressure.Geometry
open Spherical.Projection
open Spherical.Projection.Carrier
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 120000

local notation "W₀" => Carrier.Common E
local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "ρ" => (1/(n:ℝ))
open Reference Translation.Vacuum
open Reflected (reflect)
local notation "Φ" => (Reflected.change (E := E) Reflected.action)

open Grid.Orbit (Step)
variable {s : Step M E U n b ha k c D B p δ R Z H L C}
    {i : Finset (Cell (n*b))}
attribute [local irreducible] Geometry.source Cost.Stage.dispatch
open Orbit (mirror spatial)
open Spherical.Projection.Registration (vacuum)
open Seed.Cap.Occupied
open Pressure.Convolution (Carried lift)
variable (h : Orbit.Mirrored s)
local notation "X₁" => (s.x.axis s.m s.he)
local notation "R₁" => (Canvas.Reversal.isometry (spatial (n*b) ha E))
local notation "R₀" => (Canvas.Reversal.isometry (spatial n ha E))
local notation "G₁" => blocks (contact (n*b) A ha)
local notation "S₁" => active (n*b) A ha
local notation "A₁" => atoms (blocks (contact (n*b) A ha)) (active (n*b) A ha)
variable (r : ℝ) [CompleteSpace E] (hA : 3*M.radius ≤ A)
    {v : Body (n*b) ha (Carrier.Common E)}
local notation "U₀" => Reading.unscale M r s.y.width b p k
local notation "ℓ₀" => Reading.letter M r E s.y.width s.w.positive p D k
local notation "π₀" => Draw.registration s.x s.y s.w s.a
local notation "T₀" => (Balance.mean (R₁) (R₀) s.combine.transfer)

omit [CompleteSpace E] in
theorem image_value (x : Body n ha (W₀)) (j : Finset (Cell n)) :
    (U₀) j (Record.coordinate j ((R₀) x)) =
      Convolution.reversal M r ((U₀) (mirror j) (Record.coordinate (mirror j) x)) := by
  rw [entry]
  change (Spherical.Projection.Price.weight b p (4*k) j.card)⁻¹ •
    lift M (Reading.step_pos s.y.width) r
      (Spherical.Projection.Carrier.total (Φ (Record.coordinate (mirror j) x))) =
    Convolution.reversal M r ((Spherical.Projection.Price.weight b p (4*k) (mirror j).card)⁻¹ •
      lift M (Reading.step_pos s.y.width) r
        (Spherical.Projection.Carrier.total (Record.coordinate (mirror j) x)))
  rw [Orbit.mirror_card,Reflected.change_total,map_smul,Convolution.reversal_lift]
  rfl

variable (hv : Admits s v) (hv' : Admits s ((spatial (n*b) ha E).isometry v))
    (hn : ‖v‖ ≤ R+R)

include h hA hv hv' hn in
theorem output (j : Finset (Cell n)) (hj : j ∈ active n A ha) :
    (U₀) j (Record.coordinate j ((R₀) (s.combine.transfer ((R₁) v)))) =
      (U₀) j (Record.coordinate j (s.combine.transfer v)) := by
  have hn' := ((R₁).norm_map v).trans_le hn
  rw [image_value (s := s),← after r hA hv' hn' (Orbit.mirror_live hj),
    reflected_result h r v hv.original hv'.original,Convolution.reversal_twice]
  exact after r hA hv hn hj

include h hA hv hv' hn in
theorem mean_value {j : Finset (Cell n)} (hj : j ∈ active n A ha) :
    (U₀) j (Record.coordinate j ((T₀) v)) =
      (U₀) j (Record.coordinate j (s.combine.transfer v)) := by
  rw [Balance.mean,map_smul,map_add,map_smul,map_add,output h r hA hv hv' hn j hj,
    ← two_smul ℝ,inv_smul_smul₀ (two_ne_zero : (2:ℝ) ≠ 0)]

include h hA hv hv' hn in
theorem decode_balanced {j : Finset (Cell n)} (hj : j ∈ active n A ha) :
    (π₀).result (recorded s r v) j = Interpret.first s.y.board (ℓ₀) ((T₀) v) j := by
  rw [Reading.first M r s.y s.w.positive p D k _ hj,mean_value h r hA hv hv' hn hj]
  exact after r hA hv hn hj

include h hA hv hv' hn in
theorem product (t : Finset (Finset (Cell n))) (ht : t ⊆ active n A ha) :
    (∏ j ∈ t, (π₀).result (recorded s r v) j) =
      ∏ j ∈ t, Interpret.first s.y.board (ℓ₀) ((T₀) v) j :=
  prod_congr rfl fun _ hj => decode_balanced h r hA hv hv' hn (ht hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection
end
