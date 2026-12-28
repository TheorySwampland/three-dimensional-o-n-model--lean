module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Fan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Edge

/-! The slope and reflected square along the main sequence. Both
quantities select the spin state at the second coordinate of the
current stage, also when averaging several radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Collision Filter QFTInfra.Foundation
open FirstZero.Orbit (Cycle)
open scoped Topology

def slopeAt (q : Cycle) (ν : Path) (z : UnitFn) (Γ : Ring.Gauge) :=
  limUnder q.phase fun p => Lower.ref (ν p.2.2) z p.2 (Lower.shortAt Γ p.1 p.2)

namespace Layers

open Lower (direct mixAt zoneAt zone_norm_at)
open Collision.Descent (entry)

def LowersAt (q : Cycle) (ν : Path) (z : UnitFn) (Γ : Ring.Gauge) (c : ℝ) (i : ℕ) (m : ℝ) : Prop :=
  Tendsto (fun p =>
    let F := direct (ν p.2.2) z c p.2 (mixAt Γ p.1 p.2)
    entry F i 1 i 1 - 2*m*entry F i 0 (i-1) 1 + m^2*entry F (i-1) 0 (i-1) 0)
    q.spread (𝓝 0)

def Covers (q : Cycle) (Γ : Ring.Gauge) (K : ℝ) : Prop :=
  ∀ᶠ r in (q.radial : Filter ℝ), ∀ v ∈ (zoneAt Γ r).region, Leg.Admissible Γ K v

end Layers
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
end
