module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Space
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The normalized coefficient map is Lipschitz on its whole compact
domain. The physical patch coordinates are nonexpanding there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

namespace Patch

theorem model_smooth : ContDiffOn ℝ 1 model domain := by
  intro v hv
  have ha : 0 < v.1 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/4) hv.1.1
  have hb : 0 < v.2.1 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/4) hv.2.1.1
  have hc : 0 ≤ v.2.2.1 := hv.2.2.1.1
  have hd : 0 < 1+2*v.2.2.1/(v.1*v.2.1) := by positivity
  apply ContDiffAt.contDiffWithinAt
  unfold model
  fun_prop (disch := positivity)

theorem model_uniform :
    ∃ L ≥ (1:ℝ), ∀ v ∈ domain, ∀ w ∈ domain, dist (model v) (model w) ≤ L * dist v w := by
  have hs : IsCompact domain := isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_closedBall _ _)))
  have hc : Convex ℝ domain := (convex_Icc ..).prod ((convex_Icc ..).prod
    ((convex_Icc ..).prod (convex_closedBall _ _)))
  obtain ⟨K,hK⟩ := model_smooth.exists_lipschitzOnWith one_ne_zero hc hs
  exact ⟨max 1 K,le_max_left ..,fun v hv w hw => (hK.dist_le_mul v hv w hw).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)⟩

variable {P : Tile} (e : Patch P B)
include e

theorem datum_distance (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    dist (datum P x) (datum P y) ≤ ‖x-y‖ := by
  have h : |Q P.s (P.source x)-Q P.s (P.source y)| / Q P.s P.center ≤ ‖x-y‖ := by
    rw [div_le_iff₀ e.radial_pos]
    linarith only [e.relative_le hx hy,mul_nonneg e.radial_pos.le (norm_nonneg (x-y))]
  obtain ⟨h₁,h₂,h₃⟩ := e.normalized x y
  simp only [datum,Prod.dist_eq,max_le_iff,Real.dist_eq]
  refine ⟨h₁.trans h,h₂.trans h,h₃.trans h,?_⟩
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg e.coeff_nonneg,e.shift,← mul_assoc]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  linarith only [e.small_coeff,e.sensor.2,mul_le_mul_of_nonneg_left e.small e.coeff_nonneg]

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
