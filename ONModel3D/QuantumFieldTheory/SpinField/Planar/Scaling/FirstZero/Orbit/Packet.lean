module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Index

/-! The packet bounds hold along every chosen dyadic tail. The real
coefficient and the complex table thus converge at the same stage,
including when several legs of one sign coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage Packet points packet_points)
open Replica.Free (Dose)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ} {X Y : List (Point 2)} {P N : Stage → List Dose}

theorem tendsto_coeff_on {U : Tail} (hP : Packet (stage U : Filter Stage) P X)
    (hN : Packet (stage U : Filter Stage) N Y) (h : SeparatedBound ν z) (hd : X.Disjoint Y) :
    Tendsto (Cloud.value ν z P N) (stage U : Filter Stage) (𝓝 (coeff U ν z P N)) := by
  apply Cloud.tendsto_limUnder_of_bounded
  simpa only [Real.norm_eq_abs] using hP.value_bound_on hN (cluster_le U) h hd

theorem tendsto_table_on {U : Tail} (hP : Packet (stage U : Filter Stage) P X)
    (hN : Packet (stage U : Filter Stage) N Y) (h : SeparatedBound ν z) (hd : X.Disjoint Y) :
    Tendsto (fun a : Stage => Cloud.table ν z a.2 (P a) (N a)) (stage U : Filter Stage)
      (𝓝 (coeff U ν z P N : ℂ)) := by
  refine (tendsto_coeff_on hP hN h hd).ofReal.congr' ?_
  filter_upwards [hP.prob,hN.prob] with a hp hn
  exact (Cloud.table_real h.free z a.2 hp.pos hn.pos).symm

theorem tendsto_joint_on (U : Tail) (h : SeparatedBound ν z)
    (hd : X.Disjoint Y) :
    Tendsto (Cloud.value ν z (points X) (points Y)) (stage U : Filter Stage)
      (𝓝 (joint U ν z X Y)) :=
  tendsto_coeff_on ((packet_points X).mono (cluster_le U)) ((packet_points Y).mono (cluster_le U))
    h hd

theorem joint_comm_on (U : Tail) (h : SeparatedBound ν z)
    (hd : X.Disjoint Y) : joint U ν z X Y = joint U ν z Y X :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_joint_on U h hd) (tendsto_joint_on U h hd.symm)
    (Eventually.of_forall fun a => Cloud.table_comm_re ν z a.2 _ _)

theorem tendsto_coeff {U : Tail} (hP : Packet (stage U : Filter Stage) P X)
    (hN : Packet (stage U : Filter Stage) N Y) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hd : X.Disjoint Y) :
    Tendsto (Cloud.value ν z P N) (stage U : Filter Stage) (𝓝 (coeff U ν z P N)) := by
  have _ := hg
  exact tendsto_coeff_on hP hN h.separated hd

theorem tendsto_table {U : Tail} (hP : Packet (stage U : Filter Stage) P X)
    (hN : Packet (stage U : Filter Stage) N Y) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hd : X.Disjoint Y) :
    Tendsto (fun a : Stage => Cloud.table ν z a.2 (P a) (N a)) (stage U : Filter Stage)
      (𝓝 (coeff U ν z P N : ℂ)) := by
  have _ := hg
  exact tendsto_table_on hP hN h.separated hd

theorem tendsto_joint (U : Tail) (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : X.Disjoint Y) :
    Tendsto (Cloud.value ν z (points X) (points Y)) (stage U : Filter Stage)
      (𝓝 (joint U ν z X Y)) := by
  have _ := hg
  exact tendsto_joint_on U h.separated hd

theorem joint_comm (U : Tail) (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : X.Disjoint Y) : joint U ν z X Y = joint U ν z Y X := by
  have _ := hg
  exact joint_comm_on U h.separated hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
