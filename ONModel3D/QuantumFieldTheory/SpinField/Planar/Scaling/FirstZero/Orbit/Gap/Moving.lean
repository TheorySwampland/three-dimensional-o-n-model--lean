module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Result.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.General
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Moving

/-! Keep the selected lattice site as a point mass in the last packet.
The pair limit is fixed by the covariance. For the repeated positive
label the chosen cluster coefficient inherits the continuum estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap

open Collision Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Spatial (point)
open Return (Tail)
open Collision.Gap (edge deficit Setting)
open Cloud (Stage spot atom)
open Replica.Free (Dose)
open scoped Topology

def field (U : Tail) (ν : State) (z : UnitFn) (v y : Point 2) :=
  2 * joint U ν z [0] [v] * joint U ν z [0] [y] - joint U ν z [0,0] [v,y]

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
  {Γ : Ring.Gauge} {Δ : ℝ} {U : Tail}
  {x y v w : Point 2} {u α c ε : ℝ}

private theorem deficit_limit {X V Y : Stage → Dose} {A B m : ℝ}
    (hv : Tendsto (fun a : Stage => edge ν z a.2 (X a) (V a)) (stage U : Filter Stage) (𝓝 A))
    (hy : Tendsto (fun a : Stage => edge ν z a.2 (X a) (Y a)) (stage U : Filter Stage) (𝓝 B))
    (ht : Tendsto (fun a : Stage => (Cloud.table ν z a.2 [X a,X a] [V a,Y a]).re)
      (stage U : Filter Stage) (𝓝 m)) :
    Tendsto (fun a : Stage => deficit ν z a.2 (X a) (X a) (V a) (Y a))
      (stage U : Filter Stage) (𝓝 (2 * A * B - m)) := by
  rw [show 2 * A * B = A * B + B * A by ring]
  exact ((hv.mul hy).add (hy.mul hv)).sub ht

private theorem fixed_pair_at (h : SampleAt ν S z μ Γ U) (hx : x ≠ w) :
    Tendsto (fun a : Stage => edge ν z a.2 (spot x a) (spot w a))
      (stage U : Filter Stage) (𝓝 (joint U ν z [x] [w])) :=
  tendsto_joint_on U h.toSeparatedBound (X := [x]) (Y := [w]) (by simp [List.Disjoint, hx])

theorem tendsto_deficit_at (hS : Setting y v u α) (h : SampleAt ν S z μ Γ U) :
    Tendsto (fun a : Stage => deficit ν z a.2 (spot 0 a) (spot 0 a) (spot v a) (spot y a))
      (stage U : Filter Stage) (𝓝 (field U ν z v y)) :=
  deficit_limit (fixed_pair_at h hS.ne_zero.symm)
    (fixed_pair_at h hS.y_ne.symm)
    (tendsto_joint_on U h.toSeparatedBound (Collision.Gap.separated hS.ne_zero hS.y_ne))

theorem moving_pair_at (h : SampleAt ν S z μ Γ U) {i : Stage → Site}
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 w))
    (hx : x ≠ w) :
    Tendsto (fun a : Stage => edge ν z a.2 (spot x a) (atom (i a)))
      (stage U : Filter Stage) (𝓝 (Γ.kernel x w)) := by
  have hd : ([x] ++ [w]).Nodup := by simp [hx]
  rw [← h.joint_pair hx, joint_of_nodup_on h.toSnapshot hd]
  exact (readout_of_nodup_on h.toSnapshot hd).tendsto_on h.toSnapshot
    ((Cloud.packet_points [x]).mono (cluster_le U))
    (Cloud.packet_atom hi) (stage_le U) (by simp [List.Disjoint, hx])

private theorem fixed_pair (h : Sample ν S z μ Δ U) (hx : x ≠ w) :
    Tendsto (fun a : Stage => edge ν z a.2 (spot x a) (spot w a))
      (stage U : Filter Stage) (𝓝 (joint U ν z [x] [w])) :=
  fixed_pair_at h.general hx

theorem tendsto_deficit (hS : Setting y v u α) (h : Sample ν S z μ Δ U) :
    Tendsto (fun a : Stage => deficit ν z a.2 (spot 0 a) (spot 0 a) (spot v a) (spot y a))
      (stage U : Filter Stage) (𝓝 (field U ν z v y)) :=
  tendsto_deficit_at hS h.general

theorem moving_pair (h : Sample ν S z μ Δ U) {i : Stage → Site}
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 w))
    (hx : x ≠ w) :
    Tendsto (fun a : Stage => edge ν z a.2 (spot x a) (atom (i a)))
      (stage U : Filter Stage) (𝓝 (powerKernel Δ x w)) :=
  moving_pair_at h.general hi hx

theorem moving_patch_at (hS : Setting y v u α) (h : SampleAt ν S z μ Γ U) {i : Stage → Site}
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 w))
    (hw : w ∈ (Collision.Gap.patchAt Γ v u α).region) (he : Estimate U ν z [0,0] [v,w] c ε)
    (hε : 0 ≤ ε) :
    ∃ m : ℝ, |m - c| ≤ ε ∧
      Tendsto (fun a : Stage => deficit ν z a.2 (spot 0 a) (spot 0 a) (spot v a) (atom (i a)))
        (stage U : Filter Stage) (𝓝 (2 * Γ.kernel 0 v * Γ.kernel 0 w - m)) := by
  have hw₀ : w ≠ 0 := norm_pos_iff.mp ((half_pos hS.pos).trans_le (hS.norm_w_at hw).1)
  have hd := Collision.Gap.separated hS.ne_zero hw₀
  have hp := (Cloud.packet_points [0,0]).mono (cluster_le U)
  have hn := ((Cloud.smooth_spot v).mono (cluster_le U)).cons (Cloud.packet_atom hi)
  refine ⟨_, he.coeff_le_on h.toSnapshot hp hn hd hε, ?_⟩
  rw [← h.joint_pair hS.ne_zero.symm]
  exact deficit_limit (fixed_pair_at h hS.ne_zero.symm) (moving_pair_at h hi hw₀.symm)
    (tendsto_coeff_on hp hn h.toSeparatedBound hd)

theorem moving_patch (hS : Setting y v u α) (h : Sample ν S z μ Δ U) {i : Stage → Site}
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 w))
    (hw : w ∈ (Collision.Gap.patch Δ v u α).region) (he : Estimate U ν z [0,0] [v,w] c ε)
    (hε : 0 ≤ ε) :
    ∃ m : ℝ, |m - c| ≤ ε ∧
      Tendsto (fun a : Stage => deficit ν z a.2 (spot 0 a) (spot 0 a) (spot v a) (atom (i a)))
        (stage U : Filter Stage) (𝓝 (2 * powerKernel Δ 0 v * powerKernel Δ 0 w - m)) :=
  moving_patch_at hS h.general hi hw he hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap
end
