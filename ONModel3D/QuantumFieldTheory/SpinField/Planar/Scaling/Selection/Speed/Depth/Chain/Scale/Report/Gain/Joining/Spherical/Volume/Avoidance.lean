module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Protection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Projection

/-! Choose a pole on a ball around a largest item. Separation from that ball handles all exterior items, and the inner hole handles nested items. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Network Network.Flow
open Atlas (Space)
open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Graph

variable {g : Graph} {B D : ℝ}

variable {A : ℝ}


theorem shell_point (hz : ‖z‖ = 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∃ p : Space, ‖p‖ = 1 ∧ r/2 ≤ dist z p ∧ dist z p ≤ r := by
  let x : Point 2 := fun i => if i = 0 then r else 0
  have he : radius x = r := by
    rw [← sq_eq_sq₀ (show 0 ≤ radius x from Real.sqrt_nonneg _) hr,Atlas.radius_sq]
    norm_num [x]
  refine ⟨Atlas.chart z x,Atlas.chart_norm ..,?_,?_⟩
  · rw [dist_comm,← sq_le_sq₀ (by positivity) dist_nonneg,Atlas.chart_distance hz,he]
    have hu := Atlas.unit_lower (K := 1) x (by linarith only [he,hr'])
    nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg r),sq_nonneg r]
  have h := Atlas.chart_short z x 0
  rw [Atlas.chart_zero hz,sub_zero,he] at h
  exact (dist_comm ..).trans_le h

theorem Protected.avoid (h : g.Protected D B) (hD : 2 ≤ D) (hB : 1 ≤ B)
    (hs : ∀ i, D * g.finalScale B i ≤ 1) :
    ∃ w : Space, ‖w‖ = 1 ∧ g.Clearance (D/2) B w := by
  rcases isEmpty_or_nonempty (Fin g.word.1) with he|he
  · exact ⟨Atlas.north,Atlas.north_norm,fun i => (he.false i).elim⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (g.finalScale B)
    Finset.univ_nonempty
  have hd : 1 ≤ D := one_le_two.trans hD
  have hp := final_pos (g := g) hB i
  obtain ⟨p,hp',h₁,h₂⟩ := shell_point (g.norm_point i)
    (mul_nonneg (zero_le_one.trans hd) hp.le) (hs i)
  refine ⟨-p,(norm_neg _).trans hp',fun j => ?_⟩
  rw [neg_neg]
  by_cases e : i = j
  · subst j
    linarith only [h₁]
  have hj := final_pos (g := g) hB j
  have h₃ := dist_triangle (g.point i) (g.point j) p
  have h₄ := dist_triangle_right (g.point i) (g.point j) p
  rcases h e with h|h|h
  · unfold Separate at h
    linarith only [h,h₂,h₄,mul_pos (one_pos.trans_le hd) hj]
  · unfold Enclosed at h
    linarith only [h,hi j (Finset.mem_univ _),hole_le (g := g) hd hB j,
      le_mul_of_one_le_left hp.le hd,show 0 ≤ dist (g.point i) (g.point j) from dist_nonneg]
  · unfold Enclosed at h
    rw [dist_comm (g.point j) (g.point i)] at h
    linarith only [h,h₁,h₃,hole_le (g := g) hd hB i,
      mul_le_mul_of_nonneg_right hD hp.le,mul_pos (one_pos.trans_le hd) hj]

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
