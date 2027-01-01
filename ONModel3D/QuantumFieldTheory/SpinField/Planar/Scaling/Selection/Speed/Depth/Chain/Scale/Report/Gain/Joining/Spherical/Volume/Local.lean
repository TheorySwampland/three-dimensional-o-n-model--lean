module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Slope

/-! Changing charts does not move a small protected expansion far in chord distance. The estimate is uniform in the choice of the common chart. -/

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


theorem chart_pole (hw : ‖w‖ = 1) (x : Point 2) :
    dist (Atlas.chart w x) (-w) = 2 * Real.sqrt (Atlas.unit x) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity),mul_pow,Real.sq_sqrt (Atlas.unit_pos _).le,
    Atlas.Gap.pole_sq hw]
  norm_num

theorem nearby (hw : ‖w‖ = 1) {x y : Point 2}
    (hr : 0 ≤ r) (ha : r ≤ Real.sqrt (Atlas.unit x))
    (h : Atlas.unit x * radius (y-x) ≤ r) :
    dist (Atlas.chart w y) (Atlas.chart w x) ≤ 2*r := by
  let t := dist (Atlas.chart w y) (Atlas.chart w x)
  let a := Real.sqrt (Atlas.unit x)
  let b := Real.sqrt (Atlas.unit y)
  have hp : 0 < a := Real.sqrt_pos.mpr (Atlas.unit_pos x)
  have hq : 0 ≤ b := Real.sqrt_nonneg _
  have ht : 2*b ≤ t + 2*a := by
    unfold a b t
    rw [← chart_pole hw,← chart_pole hw]
    exact dist_triangle ..
  have hd : t * a ≤ b*r := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h hq)
    have he : t = b*a * radius (y-x) := by
      unfold t
      rw [Atlas.chart_dist,Real.sqrt_mul (Atlas.unit_pos _).le]
    rw [he]
    have hs : a^2 = Atlas.unit x := Real.sq_sqrt (Atlas.unit_pos _).le
    rw [← hs]
    exact le_of_eq (by ring)
  apply le_of_mul_le_mul_right _ hp
  change t * a ≤ _
  change r ≤ a at ha
  linarith only [hd,mul_le_mul_of_nonneg_right ht hr,
    mul_le_mul_of_nonneg_left ha (show 0 ≤ t from dist_nonneg)]

def Internal (g : Graph) (D B : ℝ) :=
  ∀ i, D * g.finalScale B i ≤ dist (g.point i) (-g.pole i)

theorem internal_of_bounded (h : ∀ i, radius (g.word.2 i).center ≤ 2)
    (hs : ∀ i, D * g.finalScale B i ≤ 1) : g.Internal D B := by
  intro i
  refine (hs i).trans ?_
  rw [point,chart_pole (g.unit i)]
  have he := Atlas.unit_lower (K := 1) (g.word.2 i).center (by simpa using h i)
  rw [← sq_le_sq₀ zero_le_one (by positivity),mul_pow,Real.sq_sqrt (Atlas.unit_pos _).le]
  norm_num at he ⊢
  linarith only [he]

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
