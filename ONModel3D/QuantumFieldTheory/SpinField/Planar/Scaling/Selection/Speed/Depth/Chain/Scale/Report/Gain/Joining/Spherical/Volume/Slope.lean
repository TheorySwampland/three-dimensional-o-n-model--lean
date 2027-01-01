module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Protection

/-! The distance to the pole gives a square root of the conformal unit. It changes by at most half the chord distance. -/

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


def slope (g : Graph) (w : Space) (i : Fin g.word.1) :=
  Real.sqrt (Atlas.unit ((g.place w).2 i).center)

theorem slope_pos (g : Graph) (w : Space) (i : Fin g.word.1) :
    0 < g.slope w i := Real.sqrt_pos.mpr (Atlas.unit_pos _)

theorem slope_sq (g : Graph) (w : Space) (i : Fin g.word.1) :
    g.slope w i ^ 2 = Atlas.unit ((g.place w).2 i).center :=
  Real.sq_sqrt (Atlas.unit_pos _).le

theorem slope_scale (g : Graph) (w : Space) (B : ℝ) (i : Fin g.word.1) :
    g.slope w i ^ 2 * ((g.place w).2 i).last B = g.finalScale B i := by
  rw [slope_sq,place_final]

namespace Safe

variable (h : g.Safe B w) (hB : 1 ≤ B) (hw : ‖w‖ = 1)
include h hB hw

theorem pole_distance (i : Fin g.word.1) :
    dist (g.point i) (-w) = 2 * g.slope w i := by
  rw [← sq_eq_sq₀ dist_nonneg (mul_pos two_pos (g.slope_pos w i)).le,mul_pow,
    g.slope_sq,← h.chart hB hw i,Atlas.Gap.pole_sq hw]
  norm_num

theorem compare (i j : Fin g.word.1) :
    2 * g.slope w j ≤ 2 * g.slope w i + dist (g.point i) (g.point j) := by
  rw [← h.pole_distance hB hw i,← h.pole_distance hB hw j,add_comm,dist_comm (g.point i)]
  exact dist_triangle ..

theorem chord (i j : Fin g.word.1) :
    g.slope w i * g.slope w j *
      radius (((g.place w).2 i).center - ((g.place w).2 j).center) =
      dist (g.point i) (g.point j) := by
  rw [← h.chart hB hw i,← h.chart hB hw j,Atlas.chart_dist,
    Real.sqrt_mul (Atlas.unit_pos _).le]
  rfl

theorem normalized (i : Fin g.word.1) (y : Point 2) :
    dist (Atlas.chart w y) (g.point i) =
      Real.sqrt (Atlas.unit y) * g.slope w i * radius (y-((g.place w).2 i).center) := by
  rw [← h.chart hB hw i,Atlas.chart_dist,Real.sqrt_mul (Atlas.unit_pos _).le]
  rfl

end Safe

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
