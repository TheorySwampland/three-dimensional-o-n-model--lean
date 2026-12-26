module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Gauge

/-! Short windows in the true two-point unit. Only their weights
depend on the radial function. Their supporting cubes and closed
regions are the same as for the homogeneous kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Critical.Interaction NonGaussian Filter QFTInfra.Foundation
open Cloud (Stage)
open Replica.Free (Dose)
open scoped Topology

def zoneAt (Γ : Ring.Gauge) (r : ℝ) := Γ.shell 0 Pole.tip r

def shortAt (Γ : Ring.Gauge) (r : ℝ) (a : Stage) := window (zoneAt Γ r) a.2

def mixAt (Γ : Ring.Gauge) (B : Finset ℝ) (a : Stage) : Dose :=
  (B.card : ℝ)⁻¹ • ∑ r ∈ B, shortAt Γ r a

variable {Γ : Ring.Gauge} {r : ℝ} {x : Point 2}

theorem zone_norm_at (hr : 0 < r) (hx : x ∈ (zoneAt Γ r).region) :
    7*r/8 ≤ ‖x‖ ∧ ‖x‖ ≤ 9*r/8 := zone_norm (Δ := 0) hr hx

theorem zone_time_at (hr : 0 < r) (hx : x ∈ (zoneAt Γ r).region) :
    7*r/8 ≤ x 0 ∧ x 0 ≤ 9*r/8 := zone_time (Δ := 0) hr hx

theorem zone_ne_at (hr : 0 < r) (hx : x ∈ (zoneAt Γ r).region) : x ≠ 0 :=
  zone_ne (Δ := 0) hr hx

theorem zone_pos_at (hr : 0 < r) (hx : x ∈ (zoneAt Γ r).region) : 0 < Γ.kernel 0 x :=
  Ring.Control.kernel_pos Γ (zone_ne_at hr hx).symm

theorem tendsto_origin_at {ν : State} {z : UnitFn} {ι : Type*} {L : Filter ι}
    {p : ι → Point 2} (h : Ring.Control ν z Γ)
    (hp : Tendsto p L (𝓝 x)) (hx : x ≠ 0) :
    Tendsto (fun i => Γ.kernel 0 (p i)) L (𝓝 (Γ.kernel 0 x)) := by
  have hr := radius_pos (sub_ne_zero.mpr hx.symm)
  exact (h.continuous hr).tendsto.comp
    ((radius_continuous.tendsto _).comp (hp.const_sub 0))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
end
