module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Change
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Measurable orthogonal frames in every centered chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical


theorem swing_formula (z p : Space) :
    swing z p = -(2 • (⟪north-z,p⟫ / ‖north-z‖^2) • (north-z) - p) := by
  rw [swing,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
  rfl

theorem measurable_swing : Measurable fun zp : Space × Space => swing zp.1 zp.2 := by
  simp_rw [swing_formula]
  fun_prop

theorem continuous_stereo : Continuous stereo := by
  rw [← show chart north = stereo from funext fun x => swing_self _]
  exact chart_continuous north

theorem measurable_stereo : Measurable (fun zx : Space × Point 2 => (zx.1,stereo zx.2)) :=
  measurable_fst.prodMk (continuous_stereo.measurable.comp measurable_snd)

theorem measurable_chart : Measurable fun zx : Space × Point 2 => chart zx.1 zx.2 := by
  rw [show (fun zx : Space × Point 2 => chart zx.1 zx.2) =
    (fun zp : Space × Space => swing zp.1 zp.2) ∘
      (fun zx : Space × Point 2 => (zx.1,stereo zx.2)) from rfl]
  exact measurable_swing.comp measurable_stereo

theorem measurable_coord : Measurable fun zp : Space × Space => coord zp.1 zp.2 := by
  have hc (i : Fin 4) : Measurable fun zp : Space × Space => swing zp.1 zp.2 i :=
    (PiLp.continuous_apply 2 _ i).measurable.comp measurable_swing
  exact Measurable.of_eval fun i => (measurable_const.mul (hc i.castSucc)).div
    (measurable_const.add (hc 3))

def tangent (z : Space) : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] Space where
  toFun x := swing z (flat x.ofLp)
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext i
    fin_cases i <;> simp [flat]
  map_smul' c x := by
    rw [RingHom.id_apply,← map_smul]
    congr 1
    ext i
    fin_cases i <;> simp [flat]
  norm_map' x := by
    change ‖swing z (flat x.ofLp)‖ = ‖x‖
    rw [LinearIsometryEquiv.norm_map,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq,
      EuclideanSpace.real_norm_sq_eq x,Fin.sum_univ_three]
    simp [flat]

theorem tangent_perp {z : Space} (hz : ‖z‖ = 1) (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪z,tangent z x⟫ = 0 := by
  change ⟪z,swing z (flat x.ofLp)⟫ = 0
  conv_lhs => lhs; rw [← swing_north hz]
  rw [LinearIsometryEquiv.inner_map_map,PiLp.inner_apply,Fin.sum_univ_four]
  simp [flat,north]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
