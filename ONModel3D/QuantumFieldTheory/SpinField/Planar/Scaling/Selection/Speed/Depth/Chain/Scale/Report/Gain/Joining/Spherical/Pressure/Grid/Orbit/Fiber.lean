module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Carry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance.Edge

/-! Each physical support space retains the whole graph measure at its
own scale and is preserved under the actual spatial involution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit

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
open Pressure.Convolution (Carried)
local notation "Φ" => (Reflected.change (E := E) Reflected.action)

structure Fiber (M : Model F) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) where
  space : Finset (Cell n) → Submodule ℝ (Carrier.Common E)
  support : ∀ i z, z ∈ space i →
    Carried (M.Valid Cell.center (1/(n:ℝ)) i) (Spherical.Projection.Carrier.total z)
  flip : ∀ i z, z ∈ space i → Reflected.change Reflected.action z ∈ space (mirror i)

namespace Fiber

variable (u : Fiber M E n)

abbrev states (ha : 0 ≤ A) := supported ha u.space

theorem reflected {v : Body n ha (W₀)} (hv : v ∈ u.states ha) :
    (spatial n ha E).isometry v ∈ u.states ha := by
  intro i hi
  have hh := u.flip _ _ (hv _ (mirror_live hi))
  rw [mirror_twice] at hh
  rw [spatial_at _ hi]
  exact hh

def slice (x : Record n ha (Carrier.Common E))
    (hc : ∀ v, x.sign ((spatial n ha E).isometry v) = (spatial n ha E).isometry (x.sign v)) :
    Balance.Slice (Body n ha (W₀)) where
  layer := x.layer
  state := u.states ha
  flip := (spatial n ha E).isometry
  twice := spatial_twice
  commute := hc

theorem preserved {y : Fiber M E (n*b)}
    {T : Body (n*b) ha (W₀) → Body n ha (W₀)}
    (h : ∀ v ∈ y.states ha, ‖v‖ ≤ R+R → T v ∈ u.states ha)
    (v : Body (n*b) ha (W₀)) (hv : v ∈ y.states ha) (hn : ‖v‖ ≤ R+R) :
    Balance.mean (spatial (n*b) ha E).isometry (spatial n ha E).isometry T v ∈ u.states ha :=
  (u.states ha).smul_mem _ ((u.states ha).add_mem (h v hv hn)
    (u.reflected (h _ (y.reflected hv)
      (((spatial (n*b) ha E).isometry.norm_map v).trans_le hn))))

end Fiber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit
end
