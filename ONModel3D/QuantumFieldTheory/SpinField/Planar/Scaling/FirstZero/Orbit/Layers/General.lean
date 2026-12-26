module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Check
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Gauge

/-! One comparison constant covers all points of the shells along
the inward return. It can be fixed before the outer shell is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Collision Filter QFTInfra.Foundation
open scoped Topology

def Cycle.slopeAt (q : Cycle) (ν : State) (z : UnitFn) (Γ : Ring.Gauge) :=
  limUnder q.phase fun p => Lower.ref ν z p.2 (Lower.shortAt Γ p.1 p.2)

namespace Layers

open Lower (direct mixAt zoneAt zone_norm_at)
open Descent (entry)

def LowersAt (q : Cycle) (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (c : ℝ) (i : ℕ) (m : ℝ) : Prop :=
  Tendsto (fun p =>
    let F := direct ν z c p.2 (mixAt Γ p.1 p.2)
    entry F i 1 i 1 - 2*m*entry F i 0 (i-1) 1 + m^2*entry F (i-1) 0 (i-1) 0)
    q.spread (𝓝 0)

def Covers (q : Cycle) (Γ : Ring.Gauge) (K : ℝ) : Prop :=
  ∀ᶠ r in (q.radial : Filter ℝ), ∀ v ∈ (zoneAt Γ r).region, Leg.Admissible Γ K v

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {q : Cycle}

theorem covers (h : SelectedAt ν S z μ Γ q) : ∃ K : ℝ, 0 < K ∧ Covers q Γ K := by
  obtain ⟨K,hK,hb⟩ := Leg.inner_check h
  refine ⟨K,hK,?_⟩
  filter_upwards [q.radial_pos,hb] with r hr hp v hv
  have hh := zone_norm_at hr hv
  exact hp v (by linarith only [hr,hh.1]) (by linarith only [hr,hh.2])

theorem covers_power {Δ : ℝ} (q : Cycle) (h : Regular ν z Δ) :
    Covers q (Ring.homogeneous Δ) 16 := by
  filter_upwards [q.radial_pos] with r hr v hv
  apply h.comparable (norm_pos_iff.mpr (Lower.zone_ne_at hr hv))
    (radius_pos (sub_ne_zero.mpr (Lower.zone_ne_at hr hv).symm))
  have hd := Ring.radius_le_two_norm (0-v)
  rw [zero_sub,norm_neg] at hd
  rw [zero_sub]
  linarith only [hd,norm_nonneg v]

end Layers
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
end
