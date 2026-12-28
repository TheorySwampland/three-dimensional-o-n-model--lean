module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.CubeWeight
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The value channel and all six normalized velocity channels of a
smooth reporting window are real Schwartz tests in physical units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open Fixed StatisticalMechanics.PhaseDiagram
open Critical.Interaction (Scales Reconstructs)
open QFTInfra.WightmanAxiom (JointDistribution)

namespace Sensor
open scoped ContDiff
open Matrix

variable (W : Grid.Window) (k : ℝ) (hk : 1 ≤ k) (g : SpinGroup 3)
    (u : ℝ) (b : Option Axis)

private theorem smooth_turn : ContDiff ℝ ∞ (Grid.turn g) := by
  let L : Point 2 →L[ℝ] Point 2 :=
    { toFun := Grid.turn g
      map_add' := Grid.turn_add g
      map_smul' := Grid.turn_smul g
      cont := Grid.continuous_turn.comp (continuous_const.prodMk continuous_id) }
  exact L.contDiff

private theorem smooth_velocity (a : Axis) :
    ContDiff ℝ ∞ (Grid.Window.velocity k a) := by
  have ht : ContDiff ℝ ∞ fun y : Point 2 => y ⨯₃ (Chain.probe a).2 := by
    apply contDiff_pi.mpr
    intro i
    simp only [cross_apply]
    fin_cases i <;> dsimp <;> fun_prop
  exact (contDiff_const.add ht).neg

theorem smooth_profile : ContDiff ℝ ∞ (W.profile k b g) := by
  cases b with
  | none => exact W.smooth.comp (smooth_turn g⁻¹)
  | some b =>
    exact ((W.smooth.fderiv_right (by simp)).comp (smooth_turn g⁻¹)).clm_apply
      ((smooth_turn g⁻¹).comp (smooth_velocity k b))

def raw (y : Point 2) := Real.sqrt u * Real.sqrt (k^3) * W.profile k b g (k • y)

theorem smooth_raw : ContDiff ℝ ∞ (raw W k g u b) :=
  contDiff_const.mul ((smooth_profile W k g b).comp (contDiff_const_smul k))

include hk in
theorem raw_size {y : Point 2} (hy : raw W k g u b y ≠ 0) : ‖y‖ ≤ 1 := by
  have he := W.profile_support k b g (y := k • y) (right_ne_zero_of_mul hy)
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hk)] at he
  exact (le_mul_of_one_le_left (norm_nonneg _) hk).trans he

include hk in
theorem compact_raw : HasCompactSupport (raw W k g u b) := by
  apply (isCompact_closedBall (0 : Point 2) 1).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  rw [Metric.mem_closedBall,dist_zero_right]
  exact raw_size W k hk g u b hy

def unit : RealTest :=
  (compact_raw W k hk g u b).toSchwartzMap (smooth_raw W k g u b)

def sample (Δ : ℝ) (a : Spacing) (z : Point 2) : RealTest :=
  let e : Point 2 ≃L[ℝ] Point 2 := ContinuousLinearEquiv.smulLeft (Units.mk0 a.val a.property.ne')
  a.val ^ (Δ-3) • SchwartzMap.compSubConstCLM ℝ z
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e.symm (unit W k hk g u b))

theorem sample_apply (Δ : ℝ) (a : Spacing) (z y : Point 2) :
    sample W k hk g u b Δ a z y =
      a.val ^ (Δ-3) * raw W k g u b (a.val⁻¹ • (y-z)) := rfl

theorem sample_scaled (Δ : ℝ) (a : Spacing) (z y : Point 2) :
    sample W k hk g u b Δ a z (a.val • y + z) =
      a.val ^ (Δ-3) * unit W k hk g u b y := by
  rw [sample_apply,add_sub_cancel_right,inv_smul_smul₀ a.property.ne']
  rfl

end Sensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
