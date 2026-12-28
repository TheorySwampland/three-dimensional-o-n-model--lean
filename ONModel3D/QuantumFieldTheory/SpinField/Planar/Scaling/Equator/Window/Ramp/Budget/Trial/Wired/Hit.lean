module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit.Visit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Across

/-! The hitting mass of an ordinary bridge is controlled by the
same-sign response after identifying the target. At one target the
two quantities are exactly equal by stopping before its first hold. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Thermal.Length.Arrival (visit visit_self enter_mono four four_rejoin four_nonneg)
open Thermal.Length.Weak.Exterior (at_center)
open Thermal.Ring.Patch (oneRoot)
open Current.Twist.Row.Jump (four_formula)
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E)

theorem single {q : V → ℝ} (hq : 0 ≤ q) (x y c : V) (hc : q c = 1) :
    visit g q x y (· ∈ ({c} : Finset V)) = ENNReal.ofReal (four g x y c c q) := by
  let A := fun i => i ∈ ({c} : Finset V)
  have h (i : V) (hi : A i) (r : V → ℝ) (hr : 0 ≤ r) (he : ∀ i, A i → r i = q i) :
      response g r i y = four g i y c c r := by
    obtain rfl := Finset.mem_singleton.mp hi
    rw [at_center g hr, he _ hi, hc, one_mul]
  rw [visit_self g hq, ← four_rejoin g (A := A) hq (Finset.mem_singleton_self _)
    (Finset.mem_singleton_self _)]
  exact le_antisymm
    (enter_mono g hq fun i hi r hr _ he => ENNReal.ofReal_le_ofReal (h i hi r hr he).le)
    (enter_mono g hq fun i hi r hr _ he => ENNReal.ofReal_le_ofReal (h i hi r hr he).ge)

variable (H : Finset V)

theorem mixed (x y : V) (hx : x ∉ H) (hy : y ∉ H) :
    visit g 1 x y (· ∈ H) ≤
      ENNReal.ofReal (four (wire g H) (some x) (some y) none none 1) :=
  (visit_wire g H hx hy).trans_eq (single _ zero_le_one _ _ _ rfl)

private theorem swap (x y : V) : four g x x y y 1 = four g y y x x 1 := by
  simp only [four_formula, Graph.weaken_one, Pi.one_apply, Real.sqrt_one, one_mul]
  rw [← XY.Current.fourier_inv, inv_div]

theorem bound_ennreal (x : V) (hx : x ∉ H) :
    visit g 1 x x (· ∈ H) ≤ ENNReal.ofReal (Pair.moment g H x) := by
  have h := mixed g H x x hx hx
  rw [swap] at h
  rw [Pair.moment, show oneRoot H x = some x from ite_eq_right hx]
  exact h

theorem bound (x : V) (hx : x ∉ H) :
    (visit g 1 x x (· ∈ H)).toReal ≤ Pair.moment g H x :=
  ENNReal.toReal_le_of_le_ofReal (four_nonneg ..) (bound_ennreal g H x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit
