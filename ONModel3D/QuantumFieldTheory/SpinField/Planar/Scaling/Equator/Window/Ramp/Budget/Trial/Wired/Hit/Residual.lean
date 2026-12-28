module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Across
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Identity

/-! The hard-wall comparison on residual graphs. The target and
either endpoint may have been depleted, and the endpoints may lie
in the target. Each physical endpoint retains its radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit

open NonGaussian.Bridge Thermal.Length
open Thermal.Length.Weak.Exterior (at_center comm)
open Thermal.Length.Arrival (visit visit_le four four_nonneg)
open Thermal.Ring.Patch (oneRoot)
open Chain.Signed (environment)
open Current.Twist.Row.Jump (four_formula)
open StatisticalMechanics
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E) (H : Finset V) {q : V → ℝ}

theorem any_target (x y : V) :
    visit g 1 x y (· ∈ H) ≤ ENNReal.ofReal
      (four (wire g H) (oneRoot H x) (oneRoot H y) none none 1) := by
  have hr := (visit_le g (a := x) (b := y) (B := (· ∈ H)) zero_le_one).trans
    (ENNReal.ofReal_le_ofReal (Pair.response_le g H x y))
  by_cases hx : x ∈ H
  · rw [show oneRoot H x = none from ite_eq_left hx] at hr ⊢
    rwa [at_center _ zero_le_one, Pi.one_apply, one_mul]
  by_cases hy : y ∈ H
  · rw [show oneRoot H y = none from ite_eq_left hy] at hr ⊢
    rw [comm _ _ none, at_center _ zero_le_one, Pi.one_apply, one_mul, response_comm]
    exact hr
  rw [show oneRoot H x = some x from ite_eq_right hx, show oneRoot H y = some y from ite_eq_right hy]
  exact mixed g H x y hx hy

theorem residual (hq : 0 ≤ q) (x y : V) :
    (visit g q x y (· ∈ H)).toReal ≤
      (Real.sqrt (q x) * Real.sqrt (q y)) *
        four (wire (environment g q) H) (oneRoot H x) (oneRoot H y) none none 1 := by
  rw [visit_scale g hq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_le_of_le_ofReal (four_nonneg ..) (any_target (environment g q) H x y)) (by positivity)

theorem depleted (hq : 0 ≤ q) (hu : q ≤ 1) (x y : V) :
    (visit g q x y (· ∈ H)).toReal ≤
      (Real.sqrt (q x) * Real.sqrt (q y)) *
        four (wire g H) (oneRoot H x) (oneRoot H y) none none 1 := by
  refine (residual g H hq x y).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hj (e : E) : g.weaken q e ≤ g.coupling e := by
    have hm := g.weaken_mono hu e
    rwa [NonGaussian.Bridge.Graph.weaken_one] at hm
  simp only [four_formula, Pi.one_apply, Real.sqrt_one, one_mul, NonGaussian.Bridge.Graph.weaken_one]
  exact FixedCenter.Four.Word.fourier_mono _ (g.weaken_nonneg q) hj _

theorem loop (hq : 0 ≤ q) (hu : q ≤ 1) (x : V) :
    (visit g q x x (· ∈ H)).toReal ≤ q x * Pair.moment g H x := by
  have h := depleted g H hq hu x x
  rw [Real.mul_self_sqrt (hq x)] at h
  refine h.trans_eq (congrArg (q x * ·) ?_)
  simp only [Pair.moment, wire, four_formula, Pi.one_apply, Real.sqrt_one, one_mul]
  rw [← PhaseDiagram.XY.Current.fourier_inv, inv_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit
