module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Source
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integration of the transfer inequality from zero to the observed magnitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open Classical

open MeasureTheory

namespace Network

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (g : Network V E) {x z : V} {J : E → ℝ} {u : V → ℝ}

private theorem start_integral (hl : g.LoopFree J) (hx : x ≠ z)
    (p : List (V × V)) (u : V → ℝ) :
    g.partition (g.rates J u) ((x,z) :: p) =
    ∫ t in (0 : ℝ)..u x, g.gradient (g.rates J (Function.update u x t))
      ((x,z) :: p) (g.speed J u x) := by
  have hc : Continuous (fun t => Function.update u x t) := continuous_const.update x continuous_id
  have hh := (g.continuous_gradient ((x,z) :: p) (g.speed J u x)).comp
    ((g.continuous_rates J).comp hc)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => g.deriv_start hl x z p u t) (hh.intervalIntegrable 0 (u x))
  simpa only [Function.comp_apply, Function.update_eq_self, g.zero_start hx, sub_zero]
    using! he.symm

theorem marked_le (hl : g.LoopFree J) (hJ : 0 ≤ J) (hx : x ≠ z)
    (p : List (V × V)) (hu : 0 ≤ u) :
    g.marked J x z p u ≤
      u x * ∫ t in (0 : ℝ)..u x, g.advance J x z p (Function.update u x t) := by
  rw [marked, g.start_integral hl hx]
  apply mul_le_mul_of_nonneg_left _ (hu x)
  have hc : Continuous (fun t => Function.update u x t) := continuous_const.update x continuous_id
  refine intervalIntegral.integral_mono_on (hu x)
    (((g.continuous_gradient _ _).comp ((g.continuous_rates J).comp hc)).intervalIntegrable _ _)
    (((g.continuous_advance J x z p).comp hc).intervalIntegrable _ _) ?_
  intro t ht
  have hv : 0 ≤ Function.update u x t := by
    intro y
    by_cases h : y = x
    · subst y
      rw [Function.update_self]
      exact ht.1
    · rw [Function.update_of_ne h]
      exact hu y
  have hh : g.speed J (Function.update u x t) x = g.speed J u x :=
    funext (g.speed_update hl x u t)
  rw [← hh]
  exact g.gradient_le hJ hv x z p

theorem marked_eq (hl : g.LoopFree J) (hx : x ≠ z) (u : V → ℝ) :
    g.marked J x z [] u =
      u x * ∫ t in (0 : ℝ)..u x, g.advance J x z [] (Function.update u x t) := by
  rw [marked, g.start_integral hl hx]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  have hh : g.speed J (Function.update u x t) x = g.speed J u x :=
    funext (g.speed_update hl x u t)
  rw [← hh]
  exact g.gradient_eq x z J _

end Network

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
