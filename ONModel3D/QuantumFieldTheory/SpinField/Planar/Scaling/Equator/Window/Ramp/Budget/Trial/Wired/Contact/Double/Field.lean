module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Split.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Pin

/-! Both positive labels start at the same physical vertex. The two
negative labels are at the ghost until the hard-field limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Double

open MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian.Bridge
open Thermal.Length.Arrival Thermal.Length.Weak
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot)
open LayerBridge.Twist (pinned fixAngles continuous_fixAngles)
open Susceptibility.Average.Rotor (relative integral_relative)
open Current.Twist.Row.Jump (four_formula)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (g : NonGaussian.Bridge.Graph V E) (S : Finset V) (x : V) {t : ℝ}

theorem finite (ht : 0 ≤ t) :
    Split.soft g x S t =
      four (ghost g S ht) (some x) (some x) none none 1 := by
  rw [Split.soft_eq _ _ _ ht, Split.second, div_pow, sq, sq]
  simp only [four_formula, NonGaussian.Bridge.Graph.weaken_one,
    Pi.one_apply, Real.sqrt_one, one_mul]
  rfl

theorem hard : Pair.moment g S x = Split.hard g x S := by
  let H := XY.angleWeight g.charge g.coupling 1
  let fix := fixAngles S (1 : V → Circle)
  have hf : Continuous fix := continuous_curry _ (continuous_fixAngles _)
  have hw : Continuous fun z => H (fix z) := (XY.continuous_angleWeight _ _ _).comp hf
  have ha : Continuous fun z => XY.re (fix z x ^ 2) * H (fix z) :=
    (XY.continuous_re.comp (((continuous_apply x).comp hf).pow 2)).mul hw
  have he (z : Option V → Circle) :
      (XY.evaluation (oneRoot S x) * XY.evaluation (oneRoot S x) /
        (XY.evaluation none * XY.evaluation none) : XY.Charge (Option V)) z =
          fix (relative V z) x ^ 2 := by
    change z (oneRoot S x) * z (oneRoot S x) / (z none * z none) = _
    rw [show fix (relative V z) x = _ from at_vertex S z x, div_pow, sq, sq]
  have hh : Pair.moment g S x =
      four (identify g (oneRoot S)) (oneRoot S x) (oneRoot S x) none none 1 :=
    Sector.residual_comm _ _ _ _
  rw [hh, four_formula, Split.hard]
  simp only [Pi.one_apply, Real.sqrt_one, one_mul, NonGaussian.Bridge.Graph.weaken_one]
  rw [XY.fourier, XY.coefficient, XY.partition, pinned, pinned]
  simp only [show (identify g (oneRoot S)).coupling = g.coupling from rfl, relative_weight, he]
  exact congrArg₂ (· / ·) (integral_relative ha) (integral_relative hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Double
