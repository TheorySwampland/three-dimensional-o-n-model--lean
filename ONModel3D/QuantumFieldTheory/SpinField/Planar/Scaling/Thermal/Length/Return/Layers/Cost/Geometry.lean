module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Result.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Cost.Geometry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Cost.Geometry

/-! The rounded reflected origin packet has the continuum pair limit.
The reflected packet follows the same tail as the unit packet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (stage stage_le cluster_le)
open Lower (wall image origin_ne_image)
open Cloud (Stage spot)
open Replica.Free (mirrorDose)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {c : ℝ}
    {Γ : Ring.Gauge} {U : Tail}

theorem spot_image_limit_at (h : SampleAt ν S z μ Γ U) (hc : 0 < c) :
    Tendsto (fun t : Stage => (Cloud.table (ν t.2) z t.2 [spot 0 t]
      [mirrorDose 0 ((wall c).height t.2) (spot 0 t)]).re) (stage U : Filter Stage)
      (𝓝 (Γ.kernel 0 (image c))) := by
  have hi : ([(0 : Point 2)] ++ [image c]).Nodup := by simp [origin_ne_image hc]
  have hp := (Cloud.packet_points [0]).mono (cluster_le U)
  have hn := hp.mirror (cluster_le U) (wall c)
  rw [← h.joint_pair (origin_ne_image hc), joint_of_nodup_on h.toSnapshot hi]
  exact (readout_of_nodup_on h.toSnapshot hi).tendsto_on h.toSnapshot hp hn
    (stage_le U) hi.disjoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers
