module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Smooth

/-! One common choice of mixed coefficients, including repeated labels
of a single sign. At separated points and at two pure clusters these
coefficients are identified without any subsequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter NonGaussian QFTInfra.Foundation
open Replica.Free (Dose)
open scoped Topology

def points (X : List (Point 2)) (a : Stage) := X.map (fun x => spot x a)

def joint (ν : State) (z : UnitFn) (X Y : List (Point 2)) : ℝ :=
  coeff ν z (points X) (points Y)

theorem packet_points (X : List (Point 2)) : Packet fine (points X) X := by
  have ht := packet_map (x := id) smooth_spot X
  rw [List.map_id] at ht
  exact ht

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {X Y : List (Point 2)} {c ε : ℝ} {P N : Stage → List Dose}

theorem tendsto_joint (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : X.Disjoint Y) :
    Tendsto (value ν z (points X) (points Y)) (cluster : Filter Stage) (𝓝 (joint ν z X Y)) :=
  ((packet_points X).mono cluster_le).tendsto_coeff
    ((packet_points Y).mono cluster_le) h hg hd

theorem Readout.coeff_eq (he : Readout ν z X Y c) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hP : Packet (cluster : Filter Stage) P X)
    (hN : Packet (cluster : Filter Stage) N Y) (hd : X.Disjoint Y) :
    coeff ν z P N = c :=
  tendsto_nhds_unique (hP.tendsto_coeff hN h.toRegular hg hd)
    (he.tendsto h hg hP hN cluster_le hd)

theorem Estimate.coeff_le (he : Estimate ν z X Y c ε) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hP : Packet (cluster : Filter Stage) P X)
    (hN : Packet (cluster : Filter Stage) N Y) (hd : X.Disjoint Y) (hε : 0 ≤ ε) :
    |coeff ν z P N - c| ≤ ε := by
  apply le_of_forall_pos_le_add
  intro η hη
  exact le_of_tendsto ((hP.tendsto_coeff hN h.toRegular hg hd).sub_const c).abs
    (he.transfer h hg hP hN cluster_le hd hε hη)

theorem Estimate.joint_le (he : Estimate ν z X Y c ε) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hd : X.Disjoint Y) (hε : 0 ≤ ε) :
    |joint ν z X Y - c| ≤ ε :=
  he.coeff_le h hg ((packet_points X).mono cluster_le) ((packet_points Y).mono cluster_le) hd hε

theorem joint_of_nodup (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hi : (X ++ Y).Nodup) : joint ν z X Y = Spot.list ν z X Y :=
  (readout_of_nodup h hi).coeff_eq h hg ((packet_points X).mono cluster_le)
    ((packet_points Y).mono cluster_le)
    (fun {_} hx hy => (List.nodup_append.mp hi).2.2 _ hx _ hy rfl)

theorem joint_collision (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    {b : ℕ → ℝ} (hb : CollisionLaw μ Δ b) (k : ℕ) {x y : Point 2} (hxy : x ≠ y) :
    joint ν z (List.replicate k x) (List.replicate k y) = b k * powerKernel Δ x y ^ k := by
  refine (readout_collision h hb k hxy).coeff_eq h hg
    ((packet_points _).mono cluster_le) ((packet_points _).mono cluster_le) ?_
  intro i hi hj
  exact hxy ((List.eq_of_mem_replicate hi).symm.trans (List.eq_of_mem_replicate hj))

theorem joint_comm (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : X.Disjoint Y) : joint ν z X Y = joint ν z Y X :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_joint h hg hd) (tendsto_joint h hg hd.symm)
    (Eventually.of_forall fun a => table_comm_re ν z a.2 _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
end
