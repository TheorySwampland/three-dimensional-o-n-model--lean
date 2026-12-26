module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Compare.Sites
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Linear.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone

/-! The unnormalized mark sums two replica assignments. In the
three-site term the eight assignments are averaged, so their common
error bound is unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Collision.Projection (Reading Close probeSites)

variable {W : Peak.Windows} {n : ℕ} {δ ξ η : ℝ} {F H : Reading}

theorem abs_sum_bool {f : Bool → ℝ} (h : ∀ b, |f b| ≤ ξ) : |∑ b, f b| ≤ 2 * ξ := by
  rw [Fintype.sum_bool, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (h true) (h false))

theorem compare_read (he : Close W n δ ξ F H) : |read W n F - read W n H| ≤ 2 * ξ := by
  rw [← readMap_apply, ← readMap_apply, ← map_sub, readMap_apply, read]
  refine Ring.abs_avg_le_of_forall fun i hi => ?_
  unfold mark
  exact abs_sum_bool fun c => he _ _ (mark_sites (W := W) hi c) (by simp)

theorem compare_triple (he : Close W n δ ξ F H) (hδη : δ ≤ η)
    {i j k : Site} (h : (i,j,k) ∈ far W n η) :
    |triple F i j k - triple H i j k| ≤ ξ := by
  rw [← tripleMap_apply, ← tripleMap_apply, ← map_sub, tripleMap_apply, triple,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
  rw [show ξ * 8 = 2 * (2 * (2 * ξ)) by ring]
  exact abs_sum_bool fun c => abs_sum_bool fun d => abs_sum_bool fun e =>
    he _ _ (triple_sites hδη h c d e) (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
