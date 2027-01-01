module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Transition
import Mathlib.Tactic.Linarith

/-! The double visit uses the physical two-choice registration. Its
atoms, support price and pressure are those of the original layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Network.Flow
open Spherical.Pressure
open Spherical.Pressure.Geometry (Anchor)
open Spherical.Pressure.Grid (Body canvas)
open scoped Classical

local notation "Common₀" => Spherical.Projection.Carrier.Common

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Spherical.Projection.Registration.Model F}
    {c D B p δ R Z H L C : ℝ} {k j K : ℕ}
    (x : Grid.Record (n*b) ha (Common₀ E)) (y : Grid.Record n ha (Common₀ E))
    {w : Cost.Stage M E U n b ha c D B} (a : Bool → Anchor (n*b))
    (q : Grid.Terms w k p δ R Z H L C)
    (m : Cost.Gauge (canvas (n*b) ha) (Common₀ E) (Common₀ E) k b p c D H)
    (he : x.Even m)
    [CompleteSpace E] {θ ρ s : ℝ} {v : Body (n*b) ha (Common₀ E)}

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

def grid (hK : Uniform b A K) (ht : θ ∈ Set.Ioc (0:ℝ) 1)
    (hρ : ρ^2 ≤ 1/4) (hs : 0 ≤ s) (hr : s ≤ 5*R*θ)
    (hv : ‖v‖ ≤ (ρ^2)^j*s) :
    Step (q.paired x y a m he) v K j (2*(Z*θ)) := by
  have hZ := q.capacity.lower
  have hu : 0 ≤ 2*(Z*θ) := mul_nonneg zero_le_two (mul_nonneg hZ ht.1.le)
  have hb : 2*(Z*θ) ≤ 2*Z :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hZ ht.2) zero_le_two
  let h := Occupied.labels w.width w.threshold (Grid.Draw.labels a w.positive ha) w.width
    ((by decide : 3 ≤ 4).trans w.scale) w.threshold hK
  exact decay (q.offered x y a m he) h (q.collection x y a).decoder q.packet
    hu hb ⟨ht.1.le,ht.2⟩ (by linarith) (neutral hρ hs hr j hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
