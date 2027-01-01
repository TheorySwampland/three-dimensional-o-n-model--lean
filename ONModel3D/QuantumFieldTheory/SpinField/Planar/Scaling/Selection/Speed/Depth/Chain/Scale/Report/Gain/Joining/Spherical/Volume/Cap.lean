module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Legal

/-! The chart centred on a cap controls the whole breadth by its physical radius. -/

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


def Cap (g : Graph) (B s : ℝ) (w : Space) :=
  ∀ i, dist (g.point i) w ≤ s ∧ g.finalScale B i ≤ s

namespace Cap

variable (h : g.Cap B s w) (hw : ‖w‖ = 1) (hs : s ≤ 1)
include h hw hs

theorem away (i : Fin g.word.1) : 1 ≤ dist (g.point i) (-w) := by
  have hd := dist_triangle w (g.point i) (-w)
  have he : dist w (-w) = 2 := by
    rw [dist_eq_norm,sub_neg_eq_add,← two_smul ℝ,norm_smul,hw]
    norm_num
  rw [dist_comm w (g.point i),he] at hd
  linarith only [hd,(h i).1,hs]

theorem clear (hD : 0 ≤ D) (hd : D*s ≤ 1) : g.Clearance D B w :=
  fun i => (mul_le_mul_of_nonneg_left (h i).2 hD).trans (hd.trans (h.away hw hs i))

theorem safe : g.Safe B w :=
  fun i => (h i).2.trans (hs.trans (h.away hw hs i))

theorem lower (hB : 1 ≤ B) (i : Fin g.word.1) :
    1 ≤ 4 * Atlas.unit ((g.place w).2 i).center := by
  have hu := h.away hw hs i
  rw [(h.safe hw hs).pole_distance hB hw] at hu
  have hq := pow_le_pow_left₀ zero_le_one hu 2
  rw [one_pow,mul_pow,slope_sq] at hq
  norm_num at hq
  exact hq

theorem radius_le (hB : 1 ≤ B) (hr : 0 ≤ s) (i : Fin g.word.1) :
    radius ((g.place w).2 i).center ≤ 2*s := by
  have he := pow_le_pow_left₀ dist_nonneg (h i).1 2
  rw [← (h.safe hw hs).chart hB hw,Atlas.chart_distance hw] at he
  rw [← sq_le_sq₀ (show 0 ≤ radius _ from Real.sqrt_nonneg _) (by positivity),mul_pow]
  linarith only [he,mul_le_mul_of_nonneg_right (h.lower hw hs hB i)
    (sq_nonneg (radius ((g.place w).2 i).center))]

theorem spread (hB : 1 ≤ B) (hr : 0 ≤ s) : breadth B (g.place w).2 ≤ 4*s := by
  refine breadth_le (by positivity) (fun i => ?_) fun i j => ?_
  · have he := mul_le_mul_of_nonneg_right (h.lower hw hs hB i)
      (((g.place w).2 i).last_pos hB).le
    rw [mul_assoc,g.place_final B w i,one_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_left (h i).2 (by norm_num))
  have he := dist_triangle_right (Volume.center ((g.place w).2 i).center)
    (Volume.center ((g.place w).2 j).center) (Volume.center 0)
  simp only [Volume.dist_center,sub_zero] at he
  linarith only [he,h.radius_le hw hs hB hr i,h.radius_le hw hs hB hr j]

end Cap
end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
