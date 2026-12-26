module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Geometry.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split
import Mathlib.Data.Finset.Max

/-! Minimize the shape-weighted value at each stage. The selected
points converge along the fixed ultrafilter to a point in the closed
patch. No regularity or sign of the sampled function is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Filter QFTInfra.Foundation
open Cloud (Stage cluster cluster_le mesh_limit)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology

theorem Ring.Zone.select (D : Ring.Zone) (hD : 0 < D.width) (F : Stage → Site → ℝ) :
    ∃ (i : Stage → Site) (w : Point 2), w ∈ D.region ∧
      Tendsto (fun a : Stage => point a.2 (i a)) (cluster : Filter Stage) (𝓝 w) ∧
      ∀ᶠ a : Stage in (cluster : Filter Stage), point a.2 (i a) ∈ D.region ∧
        D.shape (point a.2 (i a)) * F a (i a) ≤ D.sum a.2 (F a) := by
  have pick (a : Stage) := Finset.exists_min_image (D.sites a.2)
    (fun j => D.shape (point a.2 j) * F a j)
    (Finset.card_pos.mp (Ring.cube_card_pos a.2 D.center D.width))
  choose i hi hmin using pick
  have hin : ∀ᶠ a : Stage in (cluster : Filter Stage), point a.2 (i a) ∈ D.region :=
    ((mesh_limit.mono_left cluster_le).eventually (D.in_region hD)).mono fun a ha => ha _ (hi a)
  have hm : D.region ∈ cluster.map (fun a => point a.2 (i a)) := Ultrafilter.mem_map.mpr hin
  have hc : IsCompact D.region := isCompact_closedBall _ _
  obtain ⟨w, hw, ht⟩ := hc.ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at ht
  refine ⟨i, w, hw, ht, hin.mono fun a ha => ⟨ha, ?_⟩⟩
  refine le_trans (Ring.avg_const a.2 D.center D.width _).symm.le ?_
  exact Ring.avg_mono (hmin a)

namespace Gap

theorem Setting.select {y v : Point 2} {u α : ℝ} (hS : Setting y v u α)
    (Δ : ℝ) (F : Stage → Site → ℝ) :
    ∃ (i : Stage → Site) (w : Point 2), w ∈ (patch Δ v u α).region ∧
      Tendsto (fun a : Stage => point a.2 (i a)) (cluster : Filter Stage) (𝓝 w) ∧
      ∀ᶠ a : Stage in (cluster : Filter Stage),
        F a (i a) ≤ powerKernel Δ v (point a.2 (i a)) * (patch Δ v u α).sum a.2 (F a) := by
  have hd : 0 < (patch Δ v u α).width := div_pos hS.mul_pos (by norm_num)
  obtain ⟨i, w, hw, ht, hm⟩ := (patch Δ v u α).select hd F
  refine ⟨i, w, hw, ht, ?_⟩
  filter_upwards [hm] with a ha
  have hdist := (half_pos hS.mul_pos).trans_le (hS.dist_v ha.1).1
  have hk := powerKernel_pos Δ (dist_pos.mp hdist)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ha.2 hk.le)
  rw [← mul_assoc, mul_comm (powerKernel _ _ _), hS.shape_mul ha.1, one_mul]

end Gap
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
