module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Kernel

/-! Packet coefficients at the sampled stage inherit the separated
readings. Two groups of repeated labels give the collision reading of
this sample at the actual pair of centers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (stage stage_le cluster_le reading)
open Cloud (Stage Packet packet_points)
open Replica.Free (Dose)

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {U : Tail}
  {X Y : List (Point 2)} {c ε : ℝ} {P N : Stage → List Dose}

theorem Readout.coeff_eq_on (he : Readout U ν z X Y c) (h : Snapshot ν S z μ U)
    (hP : Packet (stage U : Filter Stage) P X) (hN : Packet (stage U : Filter Stage) N Y)
    (hd : X.Disjoint Y) : coeff U ν z P N = c :=
  tendsto_nhds_unique (tendsto_coeff_on hP hN h.toSeparatedBound hd)
    (he.tendsto_on h hP hN (stage_le U) hd)

theorem Estimate.coeff_le_on (he : Estimate U ν z X Y c ε) (h : Snapshot ν S z μ U)
    (hP : Packet (stage U : Filter Stage) P X) (hN : Packet (stage U : Filter Stage) N Y)
    (hd : X.Disjoint Y) (hε : 0 ≤ ε) : |coeff U ν z P N - c| ≤ ε := by
  apply le_of_forall_pos_le_add
  intro η hη
  exact le_of_tendsto ((tendsto_coeff_on hP hN h.toSeparatedBound hd).sub_const c).abs
    (he.transfer_on h hP hN (stage_le U) hd hε hη)

theorem Estimate.joint_le_on (he : Estimate U ν z X Y c ε) (h : Snapshot ν S z μ U)
    (hd : X.Disjoint Y) (hε : 0 ≤ ε) : |joint U ν z X Y - c| ≤ ε :=
  he.coeff_le_on h ((packet_points X).mono (cluster_le U)) ((packet_points Y).mono (cluster_le U))
    hd hε

theorem Readout.joint_eq_on (he : Readout U ν z X Y c) (h : Snapshot ν S z μ U)
    (hd : X.Disjoint Y) : joint U ν z X Y = c :=
  he.coeff_eq_on h ((packet_points X).mono (cluster_le U)) ((packet_points Y).mono (cluster_le U)) hd

theorem joint_of_nodup_on (h : Snapshot ν S z μ U) (hi : (X ++ Y).Nodup) :
    joint U ν z X Y = list U ν z X Y :=
  (readout_of_nodup_on h hi).joint_eq_on h
    (fun {_} hx hy => (List.nodup_append.mp hi).2.2 _ hx _ hy rfl)

theorem joint_collision_on (h : Snapshot ν S z μ U) (k : ℕ) {x y : Point 2} (hxy : x ≠ y) :
    joint U ν z (List.replicate k x) (List.replicate k y) = reading μ k x y := by
  refine (readout_collision_on h k hxy).joint_eq_on h ?_
  intro i hi hj
  exact hxy ((List.eq_of_mem_replicate hi).symm.trans (List.eq_of_mem_replicate hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
