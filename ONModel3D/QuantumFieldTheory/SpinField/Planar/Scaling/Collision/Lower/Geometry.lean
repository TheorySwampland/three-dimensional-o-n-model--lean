module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Cube
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! The whole offset window approaches the origin through the positive
half-space. At fixed radius a moving lattice site in this window has
a limit in its closed region along the chosen ultrafilter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter QFTInfra.Foundation
open Cloud (Stage cluster cluster_le mesh_limit)
open NonGaussian.Harmonic.Spatial (point)
open Pole (tip tip_apply tip_norm)
open scoped Topology

theorem mirror_apply (c : ℝ) (x : Point 2) : (wall c).mirror x 0 = 2*c - x 0 := by
  simp [wall, Ring.Wall.mirror]

theorem image_apply (c : ℝ) : image c 0 = 2*c := by
  rw [image, mirror_apply, Pi.zero_apply, sub_zero]

variable {Δ r : ℝ} {x : Point 2}

theorem zone_norm (hr : 0 < r) (hx : x ∈ (zone Δ r).region) :
    7*r/8 ≤ ‖x‖ ∧ ‖x‖ ≤ 9*r/8 := by
  simpa only [dist_zero_left] using Ring.shell_dist tip_norm hr hx

theorem zone_time (hr : 0 < r) (hx : x ∈ (zone Δ r).region) :
    7*r/8 ≤ x 0 ∧ x 0 ≤ 9*r/8 := by
  refine ⟨?_, (le_abs_self _).trans ((norm_le_pi_norm x 0).trans (zone_norm hr hx).2)⟩
  change dist x (0 + r • tip) ≤ 2 * (r / 16) at hx
  rw [zero_add, dist_eq_norm] at hx
  have h := (norm_le_pi_norm (x - r • tip) 0).trans hx
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tip_apply, mul_one, Real.norm_eq_abs] at h
  linarith only [(abs_le.mp h).1]

theorem zone_ne (hr : 0 < r) (hx : x ∈ (zone Δ r).region) : x ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (zone_norm hr hx).1)

theorem zone_pos (hr : 0 < r) (hx : x ∈ (zone Δ r).region) : 0 < powerKernel Δ 0 x :=
  powerKernel_pos Δ (zone_ne hr hx).symm

theorem zone_small {P : Point 2 → Prop} (hp : ∀ᶠ x in Pole.inward, P x) :
    ∀ᶠ r in (radial : Filter ℝ), ∀ x ∈ (zone Δ r).region, P x := by
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhdsWithin_iff.mp hp
  have hl : (radial : Filter ℝ) ≤ 𝓝[>] (0 : ℝ) := radial_le
  have hs : ∀ᶠ r in (radial : Filter ℝ), r < ε / 2 :=
    (hl.trans nhdsWithin_le_nhds) (gt_mem_nhds (half_pos hε))
  have hpos : ∀ᶠ r in (radial : Filter ℝ), 0 < r := hl self_mem_nhdsWithin
  filter_upwards [hpos, hs] with r hr hsmall x hx
  refine he ⟨Metric.mem_ball.mpr ?_, ?_⟩
  · rw [dist_zero_right]
    linarith only [hε, hsmall, (zone_norm hr hx).2]
  · exact lt_of_lt_of_le (by positivity) (zone_time hr hx).1

theorem zone_compact {i : Stage → Site} (hr : 0 < r)
    (hi : ∀ᶠ a in (cluster : Filter Stage), i a ∈ (zone Δ r).sites a.2) :
    ∃ x ∈ (zone Δ r).region,
      Tendsto (fun a : Stage => point a.2 (i a)) (cluster : Filter Stage) (𝓝 x) := by
  have hw : 0 < (zone Δ r).width := div_pos hr (by norm_num)
  have hm : (zone Δ r).region ∈ cluster.map (fun a => point a.2 (i a)) := by
    refine Ultrafilter.mem_map.mpr ?_
    filter_upwards [hi, (mesh_limit.mono_left cluster_le).eventually ((zone Δ r).in_region hw)]
      with a ha hb
    exact hb _ ha
  have hc : IsCompact (zone Δ r).region := isCompact_closedBall _ _
  obtain ⟨x, hx, ht⟩ := hc.ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at ht
  exact ⟨x, hx, ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
