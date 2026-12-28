module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Ingress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Ghost
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Square.Axis

/-! A zero radius removes the common field vertex from a neutral
four-point observation. The remaining factors are the four actual
radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian.Bridge
open Susceptibility.Average.Rotor (relative integral_relative)
open Scaling.Thermal.Length.Weak (ghost erase relative_erase)
open Scaling.Thermal.Length.Arrival (four)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (S : Finset I) {h : ℝ} (hh : 0 ≤ h)
    {r : Option I → ℝ}

theorem erase_four (hr : r none = 0) (a b i j : I) :
    four (ghost G S hh) (some a) (some b) (some i) (some j) r =
      four G a b i j (r ∘ some) := by
  let W := XY.angleWeight G.charge (G.weaken (r ∘ some)) 1
  let p := XY.evaluation a * XY.evaluation b / (XY.evaluation i * XY.evaluation j)
  have hw : Continuous W := XY.continuous_angleWeight _ _ _
  have hn : Continuous (fun u => XY.re (p u) * W u) :=
    (XY.continuous_re.comp (map_continuous p)).mul hw
  have he (z : Option I → Circle) :
      (XY.evaluation (some a) * XY.evaluation (some b) /
        (XY.evaluation (some i) * XY.evaluation (some j)) : XY.Charge (Option I)) z =
        p (relative I z) := by
    change z (some a) * z (some b) / (z (some i) * z (some j)) =
      (z (some a) / z none * (z (some b) / z none)) /
        (z (some i) / z none * (z (some j) / z none))
    rw [div_mul_div_comm, div_mul_div_comm, div_div_div_cancel_right]

  conv_lhs => rw [← Jump.erase_eq hr]
  rw [Jump.four_formula, Jump.four_formula]
  simp only [Pi.mul_apply, erase, Function.comp_apply, one_mul]
  congr 1
  rw [XY.fourier, XY.fourier, XY.coefficient, XY.coefficient, XY.partition, XY.partition]
  simp only [relative_erase, he]
  exact congrArg₂ (· / ·) (integral_relative hn) (integral_relative hw)

open Scaling.Thermal Scaling.Thermal.Length

theorem free_four {β : Band} {Λ : Finset Site} {q : ↥Λ → ℝ}
    (hq : q ≤ 1) {F : Site → ↥Λ} {x w v o : Site}
    (hx : (F x).val = o+x) (hw : (F w).val = o+w) (hv : (F v).val = o+v) :
    four (freeGraph (in_band β.property).1.le Λ) (F v) (F w) (F x) (F x) q ≤
      fourPoint (XY.freeState β) x x w v := by
  have hν := Return.Active.band β
  rw [four, Sector.residual_comm]
  refine (Sector.residual_mono _ hq _ _).trans
    ((Arrival.four_le_free (in_band β.property).1.le (F x) (F x) (F w) (F v)).trans_eq ?_)
  rw [Return.Label.center hν, hx, hw, hv, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub,
    ← Return.Label.center hν]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
