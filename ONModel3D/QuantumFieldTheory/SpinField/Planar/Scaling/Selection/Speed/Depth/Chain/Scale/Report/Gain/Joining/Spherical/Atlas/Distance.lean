module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Change
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Normalize a microscopic similarity by the local stereographic
metric. The comparison remains uniform even next to the omitted pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical


theorem pole_dist (x : Point 2) :
    dist (chart north x) (-north) = 2 * Real.sqrt (unit x) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity),last_identity (chart_norm _ _),mul_pow,
    Real.sq_sqrt (unit_pos x).le,chart,swing_self,stereo_last]
  ring

theorem affine_dist (a x : Point 2) (r : ℝ) (hr : 0 ≤ r) :
    dist (chart north (r • x + a)) (chart north a) =
      Real.sqrt (unit (r • x + a)) * (Real.sqrt (unit a) * (r * QFTInfra.Foundation.radius x)) := by
  have hs : QFTInfra.Foundation.radius (r • x) = r * QFTInfra.Foundation.radius x := by
    have h₁ : 0 ≤ QFTInfra.Foundation.radius x := Real.sqrt_nonneg _
    rw [← sq_eq_sq₀ (show 0 ≤ QFTInfra.Foundation.radius (r • x) from Real.sqrt_nonneg _) (by positivity),mul_pow,radius_sq,radius_sq]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [chart_dist,Real.sqrt_mul (unit_pos _).le,add_sub_cancel_right,hs,mul_assoc]

theorem normalized_dist {a x : Point 2} {r : ℝ} (hr : 0 < r)
    (ha : r ≤ Real.sqrt (unit a)) (hx : QFTInfra.Foundation.radius x ≤ 1) :
    dist (chart north ((r/unit a) • x + a)) (chart north a) ≤ 2*r := by
  let y := (r/unit a) • x + a
  let d := dist (chart north y) (chart north a)
  have hu := unit_pos a
  have hv := unit_pos y
  have hm : 2 * Real.sqrt (unit y) ≤ d + 2 * Real.sqrt (unit a) := by
    rw [← pole_dist,← pole_dist]
    exact dist_triangle _ _ _
  have h : d * Real.sqrt (unit a) = Real.sqrt (unit y) * r * QFTInfra.Foundation.radius x := by
    unfold d y
    rw [affine_dist _ _ _ (div_pos hr hu).le]
    field_simp
    ring_nf
    rw [Real.sq_sqrt hu.le]
    ring
  have h₁ := h.trans_le (mul_le_of_le_one_right
    (mul_nonneg (Real.sqrt_nonneg _) hr.le) hx)
  have h₂ := mul_le_mul_of_nonneg_right hm hr.le
  have h₃ := mul_le_mul_of_nonneg_left ha (show 0 ≤ d from dist_nonneg)
  refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.mpr hu)
  change d * _ ≤ _
  linarith only [h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
