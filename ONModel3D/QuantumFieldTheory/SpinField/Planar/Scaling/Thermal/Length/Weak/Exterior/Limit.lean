module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Gram
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Pin
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Ghost

/-! A fixed-strength one-root coefficient and the hard-pinned limit of its mixed three-point test use the same finite angular measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory Filter StatisticalMechanics PhaseDiagram NonGaussian Arrival
open LayerBridge.Twist (pinned pinned_pos scale_pos fixAngles continuous_fixAngles)
open Susceptibility.Average.Rotor (relative integral_relative)
open Thermal.Ring (identify)
open Ring.Patch (oneRoot)
open Current.Twist.Row.Jump (four_formula)
open scoped Topology

namespace Exterior

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : Bridge.Graph V E) (S : Finset V) (x v : V) {t : ℝ}

def test (z : V → Circle) := XY.re (z v / (z x * z x))

omit [Fintype V] [DecidableEq V] in
theorem continuous_test : Continuous (test x v) :=
  XY.continuous_re.comp ((continuous_apply v).div' ((continuous_apply x).mul (continuous_apply x)))

def ratio (t : ℝ) :=
  (∫ z, test x v z * tilt g S t z ∂XY.product V) /
  (∫ z, tilt g S t z ∂XY.product V)

def hard :=
  four (identify g (oneRoot S)) (oneRoot S v) none (oneRoot S x) (oneRoot S x) 1

private theorem divide (a b c : Circle) :
    a * b / (c*c) = (a/b) / ((c/b)*(c/b)) := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

theorem ratio_eq (ht : 0 ≤ t) :
    ratio g S x v t = four (ghost g S ht) (some v) none (some x) (some x) 1 := by
  have hm := (continuous_test x v).fun_mul (tilt_continuous g S t)
  have he (z : Option V → Circle) : XY.re
      ((XY.evaluation (some v) * XY.evaluation none /
        (XY.evaluation (some x) * XY.evaluation (some x)) : XY.Charge (Option V)) z) =
        test x v (relative V z) := congrArg XY.re (divide _ _ _)
  symm
  simp only [four_formula,Bridge.Graph.weaken_one,Pi.one_apply,Real.sqrt_one,one_mul]
  rw [ratio,XY.fourier,XY.coefficient,XY.partition]
  simp only [relative_full,he]
  exact congrArg₂ (· / ·) (integral_relative hm) (integral_relative (tilt_continuous g S t))

theorem hard_eq :
    hard g S x v =
      pinned S (fun z => test x v z * XY.angleWeight g.charge g.coupling 1 z) 1 /
      pinned S (XY.angleWeight g.charge g.coupling 1) 1 := by
  let H := XY.angleWeight g.charge g.coupling 1
  let fix := fixAngles S (1 : V → Circle)
  have hf : Continuous fix := continuous_curry _ (continuous_fixAngles _)
  have hw : Continuous fun z => H (fix z) := (XY.continuous_angleWeight _ _ _).comp hf
  have ha := ((continuous_test x v).comp hf).fun_mul hw
  have he (z : Option V → Circle) : XY.re
      ((XY.evaluation (oneRoot S v) * XY.evaluation none /
        (XY.evaluation (oneRoot S x) * XY.evaluation (oneRoot S x)) :
          XY.Charge (Option V)) z) = test x v (fix (relative V z)) := by
    unfold test fix
    rw [at_vertex S z v,at_vertex S z x]
    exact congrArg XY.re (divide _ _ _)
  simp only [hard,four_formula,Bridge.Graph.weaken_one,Pi.one_apply,Real.sqrt_one,one_mul]
  rw [XY.fourier,XY.coefficient,XY.partition,pinned,pinned]
  simp only [show (identify g (oneRoot S)).coupling = g.coupling from rfl,relative_weight,he]
  exact congrArg₂ (· / ·) (integral_relative ha) (integral_relative hw)

theorem limit : Tendsto (ratio g S x v) atTop (𝓝 (hard g S x v)) := by
  have hw := XY.continuous_angleWeight g.charge g.coupling 1
  have hf := (continuous_test x v).fun_mul hw
  have hp := pinned_pos S hw (fun _ => Real.exp_pos _) ((1 : V → Circle) ∘ id)
  rw [hard_eq]
  refine ((LayerBridge.Twist.tendsto_star S id 1 hf).div
    (LayerBridge.Twist.tendsto_star S id 1 hw) hp.ne').congr' ?_
  filter_upwards with t
  simp only [ratio,Pi.div_apply,div_div_div_cancel_right₀ (scale_pos S t).ne',tilt_eq,mul_assoc]

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
