module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Slab.Geometry

/-! The reflected pairing reads the collision at the actual separation
of the two centers on each mesh of the varying path. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (fine fine_le reading unitReading cluster_le stage_le)
open Cloud (Stage Packet points packet_points one InSet)
open Replica.Free (Dose)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {U : Tail}
    {k : ℕ} {x y : Point 2} {X Y : List (Point 2)} {w : Ring.Wall}
    {L : Filter Stage} {P Q A B : Stage → List Dose}

theorem one_collision_on (hp : Packet L P (List.replicate k x))
    (hq : Packet L Q (List.replicate k y)) (hl : L ≤ fine U) (h : Snapshot ν S z μ U)
    (hy : y ≠ w.mirror x) :
    Tendsto (fun a : Stage => one (ν a.2) z a.2 w.axis (w.height a.2) (P a) [] (Q a) []) L
      (𝓝 (reading μ k y (w.mirror x))) := by
  have hm := hp.mirror (hl.trans (fine_le U)) w
  rw [List.map_replicate] at hm
  have hd : (List.replicate k y).Disjoint (List.replicate k (w.mirror x)) := by
    intro u hu hv
    exact hy ((List.eq_of_mem_replicate hu).symm.trans (List.eq_of_mem_replicate hv))
  refine ((readout_collision_on h k hy).tendsto_on h hq hm hl hd).congr'
    (Eventually.of_forall fun a => ?_)
  simp only [one, Cloud.value, List.map_nil, List.nil_append, List.append_nil]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
