module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Edge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Symmetry

/-! The rounded reflected origin packet has the continuum pair limit.
At a fixed positive wall, a uniform gap separates both windows near
the origin from both reflected windows, including the mesh error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter QFTInfra.Foundation
open Cloud (Stage cluster cluster_le mesh_limit spot table)
open NonGaussian.Harmonic.Spatial (point unit_zero)
open Replica.Free (Dose mirrorDose mirrorDose_support)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ c : ℝ}
    {ι : Type*} {L : Filter ι} {a : ι → Stage} {v : ι → Dose}

private theorem origin_ne_image (hc : 0 < c) : 0 ≠ image c := by
  have ht : 0 < image c 0 := (mul_pos zero_lt_two hc).trans_eq (image_apply c).symm
  exact fun he => ht.ne (congrFun he 0)

theorem spot_image_limit (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : 0 < c) :
    Tendsto (fun t : Stage => (table ν z t.2 [spot 0 t]
      [mirrorDose 0 ((wall c).height t.2) (spot 0 t)]).re) (cluster : Filter Stage)
      (𝓝 (powerKernel Δ 0 (image c))) := by
  have hi : ([(0 : Point 2)] ++ [image c]).Nodup := by simp [origin_ne_image hc]
  have hp := (Cloud.packet_points [0]).mono cluster_le
  have hn := hp.mirror cluster_le (wall c)
  rw [← Spot.list_pair h hu (origin_ne_image hc)]
  exact (Cloud.readout_of_nodup h hi).tendsto h hg hp hn cluster_le hi.disjoint

theorem Thin.mirror_gap (ht : Thin L a v) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in L, ∀ u ∈ [v t, spot 0 (a t)], ∀ w ∈ [v t, spot 0 (a t)],
      ∀ i ∈ u.support, ∀ j ∈ (mirrorDose 0 ((wall c).height (a t).2) w).support,
        δ ≤ dist (point (a t).2 i) (point (a t).2 j) := by
  let δ := dist 0 (image c) / 4
  have hδ : 0 < δ := div_pos (dist_pos.mpr (origin_ne_image hc)) (by norm_num)
  have hn : ∀ᶠ t in L, ∀ u ∈ [v t, spot 0 (a t)], ∀ i ∈ u.support,
      dist (point (a t).2 i) 0 ≤ δ := by
    have hspot := ((Cloud.smooth_spot 0).mono cluster_le).located δ hδ
    filter_upwards [ht.near δ hδ, ht.stage.eventually hspot] with t h₁ h₂ u hu i hi
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [dist_zero_right]
      exact h₁ i hi
    · rw [List.mem_singleton.mp hu] at hi
      exact (h₂ i hi).le
  have hm := unit_zero ((mesh_limit.mono_left cluster_le).comp ht.stage)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
