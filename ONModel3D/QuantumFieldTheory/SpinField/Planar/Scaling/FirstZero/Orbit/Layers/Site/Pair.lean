module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Site.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Plane
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Transfer

/-! A packet of two distinct positive-time centers is resolved on
the chosen tail by separating it from the origin with a plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage spot Packet)
open Replica.Free (Dose)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {Γ : Ring.Gauge} {U : Tail}

theorem pair_limit_at (h : SampleAt ν S z μ Γ U) {N : Stage → List Dose} {x y : Point 2}
    (hn : Packet (stage U : Filter Stage) N [x,y])
    (hx : 0 < x 0) (hy : 0 < y 0) (hne : x ≠ y) :
    Tendsto (fun a => (Cloud.table ν z a.2 [spot 0 a, spot 0 a] (N a)).re)
      (stage U : Filter Stage) (𝓝 (joint U ν z [0,0] [x,y])) := by
  obtain ⟨w,hw⟩ := Cloud.isolated_left (x := 0) (U := []) (V := [x,y]) (by simp [hx,hy])
  have he := resolved_one_at h hw (by simp [hne]) 2
  exact Readout.tendsto_on he h.toSnapshot ((Cloud.packet_points [0,0]).mono (cluster_le U))
    hn (stage_le U) (hw.replicate_disjoint (by simp) 2)

theorem pair_limit (h : Sample ν S z μ Δ U) {N : Stage → List Dose} {x y : Point 2}
    (hn : Packet (stage U : Filter Stage) N [x,y])
    (hx : 0 < x 0) (hy : 0 < y 0) (hne : x ≠ y) :
    Tendsto (fun a => (Cloud.table ν z a.2 [spot 0 a, spot 0 a] (N a)).re)
      (stage U : Filter Stage) (𝓝 (joint U ν z [0,0] [x,y])) :=
  pair_limit_at h.general hn hx hy hne

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
