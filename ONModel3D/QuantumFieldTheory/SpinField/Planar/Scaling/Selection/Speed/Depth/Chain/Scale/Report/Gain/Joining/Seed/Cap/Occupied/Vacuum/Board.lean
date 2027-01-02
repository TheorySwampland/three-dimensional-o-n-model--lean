module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Entry

/-! Decode precisely the original letters at all active connected sets. A single input is then valid for every unmarked or exterior reading on that board. -/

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

local notation "U₀" => entry S P ha b p k f
variable {hn : 0 < n}
local notation "L₀" => lift M (Grid.Reading.step_pos hn) r

theorem decoded {φ : Convolution.Space M r →ₗ[ℝ] ℝ} {D : ℝ}
    {x : Grid.Record n ha (W)} {hb : 0 < b}
    (h : Grid.Reading.Measures x hb p D k φ)
    (h₀ : (L₀) (f ∅) = 1)
    (hm : ∀ v w, (Geometry.contact n A ha).Apart v w →
      (L₀) (f (v ∪ w)) = (L₀) (f v) * (L₀) (f w)) :
    x.layer.Z (U₀) = ∑ v ∈ univ.powerset, φ ((L₀) (f v)) :=
  h.split _ (fun v => (L₀) (f v)) h₀ hm
    (fun _ hi => at_entry S P ha b p k f M r x.width hb hi)

theorem coordinate_bound (hi : i ∈ active n A ha) :
    ‖G₀ i (U₀)‖ ≤ (1 + ‖S‖ * ‖P i‖) * ((fee₀) i.card * ‖f i‖) := by
  have hw : 0 ≤ (fee₀) i.card := by
    rw [Spherical.Projection.Price.weight,Spherical.Projection.Price.extra]
    split <;> positivity
  rw [coordinate S P ha b p k f hi]
  refine ((enter S P i).le_of_opNorm_le (enter_bound S P i) _).trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
