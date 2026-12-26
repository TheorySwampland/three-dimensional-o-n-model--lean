module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Result.Basic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Cost.Geometry

/-! The rounded reflected origin packet has the continuum pair limit.
At a fixed positive wall, a uniform gap separates both windows near
the origin from both reflected windows, including the mesh error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Lower (wall image origin_ne_image)
open Cloud (Stage mesh_limit spot)
open NonGaussian.Harmonic.Spatial (point unit_zero)
open Replica.Free (Dose mirrorDose mirrorDose_support)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ c : ℝ}
    {Γ : Ring.Gauge} {U : Tail} {ι : Type*} {L : Filter ι} {a : ι → Stage} {v : ι → Dose}

theorem spot_image_limit_at (h : SampleAt ν S z μ Γ U) (hc : 0 < c) :
    Tendsto (fun t : Stage => (Cloud.table ν z t.2 [spot 0 t]
      [mirrorDose 0 ((wall c).height t.2) (spot 0 t)]).re) (stage U : Filter Stage)
      (𝓝 (Γ.kernel 0 (image c))) := by
  have hi : ([(0 : Point 2)] ++ [image c]).Nodup := by simp [origin_ne_image hc]
  have hp := (Cloud.packet_points [0]).mono (cluster_le U)
  have hn := hp.mirror (cluster_le U) (wall c)
  rw [← h.joint_pair (origin_ne_image hc), joint_of_nodup_on h.toSnapshot hi]
  exact (readout_of_nodup_on h.toSnapshot hi).tendsto_on h.toSnapshot hp hn
    (stage_le U) hi.disjoint

theorem spot_image_limit (h : Sample ν S z μ Δ U) (hc : 0 < c) :
    Tendsto (fun t : Stage => (Cloud.table ν z t.2 [spot 0 t]
      [mirrorDose 0 ((wall c).height t.2) (spot 0 t)]).re) (stage U : Filter Stage)
      (𝓝 (powerKernel Δ 0 (image c))) :=
  spot_image_limit_at h.general hc

theorem Thin.mirror_gap (ht : Thin U L a v) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in L, ∀ u ∈ [v t, spot 0 (a t)], ∀ w ∈ [v t, spot 0 (a t)],
      ∀ i ∈ u.support, ∀ j ∈ (mirrorDose 0 ((wall c).height (a t).2) w).support,
        δ ≤ dist (point (a t).2 i) (point (a t).2 j) := by
  let δ := dist 0 (image c) / 4
  have hδ : 0 < δ := div_pos (dist_pos.mpr (origin_ne_image hc)) (by norm_num)
  have hn : ∀ᶠ t in L, ∀ u ∈ [v t, spot 0 (a t)], ∀ i ∈ u.support,
      dist (point (a t).2 i) 0 ≤ δ := by
    have hspot := ((Cloud.smooth_spot 0).mono (cluster_le U)).located δ hδ
    filter_upwards [ht.near δ hδ, ht.stage.eventually hspot] with t h₁ h₂ u hu i hi
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [dist_zero_right]
      exact h₁ i hi
    · rw [List.mem_singleton.mp hu] at hi
      exact (h₂ i hi).le
  have hm := unit_zero ((mesh_limit.mono_left (cluster_le U)).comp ht.stage)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hn,hm.eventually_le_const hδ] with t h hmesh u hu w hw i hi j hj
  rw [mirrorDose_support] at hj
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
  have h₁ := h u hu i hi
  rw [dist_comm] at h₁
  have h₂ : dist (point (a t).2 ((wall c).flip (a t).2 k)) (image c) ≤ δ + δ := by
    refine (dist_triangle _ ((wall c).mirror (point (a t).2 k)) _).trans
      (add_le_add (((wall c).dist_mirror _ _).trans hmesh) ?_)
    rw [image, (wall c).mirror_isometry.dist_eq]
    exact h w hw k hk
  change δ ≤ dist (point (a t).2 i) (point (a t).2 ((wall c).flip (a t).2 k))
  have hd := dist_triangle4 0 (point (a t).2 i)
    (point (a t).2 ((wall c).flip (a t).2 k)) (image c)
  unfold δ at *
  linarith only [hd, h₁, h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
