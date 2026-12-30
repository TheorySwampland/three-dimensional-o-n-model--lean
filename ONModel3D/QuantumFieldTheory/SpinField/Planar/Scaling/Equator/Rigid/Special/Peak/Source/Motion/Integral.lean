module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integration along the special motion, before and after
regularizing a crossing of the pole. At a regular point the
integrand is precisely the infinitesimal length change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

def velocity (ρ : ℝ) (q z : Point 2) (u : ℝ) :=
  (ρ * (2 * u * quadratic q)) / localTerm ρ q u -
    (rate q z u + ρ * (2 * u * quadratic q) * (1 + quadratic z)) / mixedTerm ρ q z u

variable {ρ : ℝ} {q z : Point 2} {u : ℝ}

theorem local_derivative (ρ : ℝ) (q : Point 2) (u : ℝ) :
    HasDerivAt (localTerm ρ q) (ρ * (2 * u * quadratic q)) u := by
  have h := (((hasDerivAt_id' u).pow 2).mul_const (quadratic q)).const_add 1
  convert (h.const_mul ρ).const_add 1 using 1
  · rfl
  · simp

theorem mixed_derivative (ρ : ℝ) (q z : Point 2) (u : ℝ) :
    HasDerivAt (mixedTerm ρ q z) (rate q z u + ρ * (2 * u * quadratic q) * (1 + quadratic z)) u := by
  have h := (((hasDerivAt_id' u).pow 2).mul_const (quadratic q)).const_add 1
  convert (denominator_deriv q z u).add ((h.const_mul ρ).mul_const (1 + quadratic z)) using 1
  · rfl
  · simp

theorem direction_derivative (hρ : 0 ≤ ρ) (hh : 0 < mixedTerm ρ q z u) :
    HasDerivAt (fun v => Cap.direction ρ z (v • q)) (velocity ρ q z u) u := by
  have h₁ := (local_derivative ρ q u).log (localTerm_pos hρ q u).ne'
  have h₂ := (mixed_derivative ρ q z u).log hh.ne'
  have hd := ((h₁.add_const (log (1 + ρ * (1 + quadratic z)))).sub h₂).sub_const (log (1 + ρ))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [(mixed_derivative ρ q z u).continuousAt.eventually (lt_mem_nhds hh)] with v hv
  exact direction_eq hρ hv

theorem velocity_continuous (hρ : 0 < ρ) (q z : Point 2) : Continuous (velocity ρ q z) := by
  have hl : Continuous (localTerm ρ q) := continuous_iff_continuousAt.mpr
    (fun u => (local_derivative ρ q u).continuousAt)
  have hm : Continuous (mixedTerm ρ q z) := continuous_iff_continuousAt.mpr
    (fun u => (mixed_derivative ρ q z u).continuousAt)
  exact (Continuous.div (by fun_prop) hl (fun u => (localTerm_pos hρ.le q u).ne')).sub
    (Continuous.div (by unfold rate; fun_prop) hm (fun u => (mixedTerm_pos hρ q z u).ne'))

theorem integral_velocity (hρ : 0 < ρ) (q z : Point 2) :
    (∫ u in (0 : ℝ)..1, velocity ρ q z u) = Cap.direction ρ z q := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => direction_derivative hρ.le (mixedTerm_pos hρ q z u))
    ((velocity_continuous hρ q z).intervalIntegrable _ _),
    one_smul, zero_smul, Cap.direction_first, sub_zero]

theorem velocity_zero (q z : Point 2) (u : ℝ) :
    velocity 0 q z u = -(q ⬝ᵥ path q z u / 2) := by
  rw [path_dot]
  simp [velocity, mixedTerm]

theorem velocity_limit (h : 0 < denominator q z u) :
    Tendsto (fun ρ => velocity ρ q z u) (𝓝[>] (0 : ℝ)) (𝓝 (-(q ⬝ᵥ path q z u / 2))) := by
  rw [← velocity_zero]
  have hc : ContinuousAt (fun ρ => velocity ρ q z u) 0 := by
    have h₁ : localTerm 0 q u ≠ 0 := (localTerm_pos le_rfl _ _).ne'
    have h₂ : mixedTerm 0 q z u ≠ 0 := by simpa [mixedTerm] using h.ne'
    unfold velocity
    apply ContinuousAt.sub
    · apply ContinuousAt.div
      · fun_prop
      · unfold localTerm
        fun_prop
      · exact h₁
    · apply ContinuousAt.div
      · fun_prop
      · unfold mixedTerm
        fun_prop
      · exact h₂
  exact hc.continuousWithinAt.tendsto

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
