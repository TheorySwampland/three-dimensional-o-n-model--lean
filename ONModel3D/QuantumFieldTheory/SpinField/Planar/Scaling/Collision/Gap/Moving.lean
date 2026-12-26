module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Geometry.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Symmetry

/-! Keep the selected lattice site as a point mass in the last packet.
The pair limit is fixed by the covariance. For the repeated positive
label the chosen cluster coefficient inherits the continuum estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

open Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Spatial (point)
open Cloud (Stage cluster cluster_le spot atom)
open Replica.Free (Dose)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {x y v w : Point 2} {u α c ε : ℝ}

private theorem deficit_limit {X V Y : Stage → Dose} {A B m : ℝ}
    (hv : Tendsto (fun a : Stage => edge ν z a.2 (X a) (V a)) (cluster : Filter Stage) (𝓝 A))
    (hy : Tendsto (fun a : Stage => edge ν z a.2 (X a) (Y a)) (cluster : Filter Stage) (𝓝 B))
    (ht : Tendsto (fun a : Stage => (Cloud.table ν z a.2 [X a,X a] [V a,Y a]).re)
      (cluster : Filter Stage) (𝓝 m)) :
    Tendsto (fun a : Stage => deficit ν z a.2 (X a) (X a) (V a) (Y a))
      (cluster : Filter Stage) (𝓝 (2 * A * B - m)) := by
  rw [show 2 * A * B = A * B + B * A by ring]
  exact ((hv.mul hy).add (hy.mul hv)).sub ht

private theorem separated (hv : v ≠ 0) (hy : y ≠ 0) :
    ([0,0] : List (Point 2)).Disjoint [v,y] := by
  intro i hi hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hi hj
  subst i
  exact hj.elim hv.symm hy.symm

private theorem fixed_pair (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) (hx : x ≠ w) :
    Tendsto (fun a : Stage => edge ν z a.2 (spot x a) (spot w a))
      (cluster : Filter Stage) (𝓝 (Cloud.joint ν z [x] [w])) :=
  Cloud.tendsto_joint h hg (X := [x]) (Y := [w]) (by simp [List.Disjoint, hx])

theorem Setting.tendsto_deficit (hS : Setting y v u α) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) :
    Tendsto (fun a : Stage => deficit ν z a.2 (spot 0 a) (spot 0 a) (spot v a) (spot y a))
      (cluster : Filter Stage) (𝓝 (field ν z v y)) :=
  deficit_limit (fixed_pair h.toRegular hg hS.ne_zero.symm)
    (fixed_pair h.toRegular hg hS.y_ne.symm)
    (Cloud.tendsto_joint h.toRegular hg (separated hS.ne_zero hS.y_ne))

theorem moving_pair (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) {i : Stage → Site}
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (cluster : Filter Stage) (𝓝 w))
    (hx : x ≠ w) :
    Tendsto (fun a : Stage => edge ν z a.2 (spot x a) (atom (i a)))
      (cluster : Filter Stage) (𝓝 (powerKernel Δ x w)) := by
  rw [← Spot.list_pair h hu hx]
  have hd : ([x] ++ [w]).Nodup := by simp [hx]
  exact (Cloud.readout_of_nodup h hd).tendsto h hg ((Cloud.packet_points [x]).mono cluster_le)
    (Cloud.packet_atom hi) cluster_le (by simp [List.Disjoint, hx])

theorem Setting.moving_patch (hS : Setting y v u α) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hu : UnitCovariance μ Δ) {i : Stage → Site}
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (cluster : Filter Stage) (𝓝 w))
    (hw : w ∈ (patch Δ v u α).region) (he : Cloud.Estimate ν z [0,0] [v,w] c ε)
    (hε : 0 ≤ ε) :
    ∃ m : ℝ, |m - c| ≤ ε ∧
      Tendsto (fun a : Stage => deficit ν z a.2 (spot 0 a) (spot 0 a) (spot v a) (atom (i a)))
        (cluster : Filter Stage) (𝓝 (2 * powerKernel Δ 0 v * powerKernel Δ 0 w - m)) := by
  have hw₀ : w ≠ 0 := norm_pos_iff.mp ((half_pos hS.pos).trans_le (hS.norm_w hw).1)
  have hd := separated hS.ne_zero hw₀
  have hp := (Cloud.packet_points [0,0]).mono cluster_le
  have hn := ((Cloud.smooth_spot v).mono cluster_le).cons (Cloud.packet_atom hi)
  refine ⟨_, he.coeff_le h hg hp hn hd hε, ?_⟩
  rw [← Cloud.joint_pair h hg hu hS.ne_zero.symm]
  exact deficit_limit (fixed_pair h.toRegular hg hS.ne_zero.symm) (moving_pair h hg hu hi hw₀.symm)
    (hp.tendsto_coeff hn h.toRegular hg hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
