module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Kernel

/-! Packet coefficients at the sampled stage inherit the separated
readings. Two groups of repeated labels give the collision reading of
this sample at the actual pair of centers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage Packet packet_points)
open Replica.Free (Dose)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}
  {X Y : List (Point 2)} {c ε : ℝ} {P N : Stage → List Dose}

theorem Readout.coeff_eq (he : Readout U ν z X Y c) (h : Sample ν S z μ Δ U)
    (hP : Packet (stage U : Filter Stage) P X) (hN : Packet (stage U : Filter Stage) N Y)
    (hd : X.Disjoint Y) : coeff U ν z P N = c :=
  tendsto_nhds_unique (tendsto_coeff hP hN h.toRegular h.grid hd)
    (he.tendsto h hP hN (stage_le U) hd)

theorem Estimate.coeff_le (he : Estimate U ν z X Y c ε) (h : Sample ν S z μ Δ U)
    (hP : Packet (stage U : Filter Stage) P X) (hN : Packet (stage U : Filter Stage) N Y)
    (hd : X.Disjoint Y) (hε : 0 ≤ ε) : |coeff U ν z P N - c| ≤ ε := by
  apply le_of_forall_pos_le_add
  intro η hη
  exact le_of_tendsto ((tendsto_coeff hP hN h.toRegular h.grid hd).sub_const c).abs
    (he.transfer h hP hN (stage_le U) hd hε hη)

theorem Estimate.joint_le (he : Estimate U ν z X Y c ε) (h : Sample ν S z μ Δ U)
    (hd : X.Disjoint Y) (hε : 0 ≤ ε) : |joint U ν z X Y - c| ≤ ε :=
  he.coeff_le h ((packet_points X).mono (cluster_le U)) ((packet_points Y).mono (cluster_le U))
    hd hε

theorem Readout.joint_eq (he : Readout U ν z X Y c) (h : Sample ν S z μ Δ U)
    (hd : X.Disjoint Y) : joint U ν z X Y = c :=
  he.coeff_eq h ((packet_points X).mono (cluster_le U)) ((packet_points Y).mono (cluster_le U)) hd

theorem joint_of_nodup (h : Sample ν S z μ Δ U) (hi : (X ++ Y).Nodup) :
    joint U ν z X Y = list U ν z X Y :=
  (readout_of_nodup h hi).joint_eq h
    (fun {_} hx hy => (List.nodup_append.mp hi).2.2 _ hx _ hy rfl)

theorem joint_collision (h : Sample ν S z μ Δ U) (k : ℕ) {x y : Point 2} (hxy : x ≠ y) :
    joint U ν z (List.replicate k x) (List.replicate k y) = reading μ k x y := by
  refine (readout_collision h k hxy).joint_eq h ?_
  intro i hi hj
  exact hxy ((List.eq_of_mem_replicate hi).symm.trans (List.eq_of_mem_replicate hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
