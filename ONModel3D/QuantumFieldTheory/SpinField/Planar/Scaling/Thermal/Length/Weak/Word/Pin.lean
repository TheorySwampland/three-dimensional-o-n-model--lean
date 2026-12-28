module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Word.Copy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Reflect
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Pin
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Ghost

/-! A neutral charge on an identified block is the strong field limit of the corresponding one-root test. Equal numbers of positive and negative labels give neutrality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory Filter StatisticalMechanics PhaseDiagram NonGaussian Bridge.Arm
open LayerBridge.Twist (pinned pinned_pos scale_pos fixAngles continuous_fixAngles)
open Susceptibility.Average.Rotor (relative integral_relative)
open Thermal.Ring (identify)
open Ring.Patch (oneRoot)
open scoped Topology

namespace Word

variable {V E : Type} {p : XY.Charge V}

def Neutral (p : XY.Charge V) : Prop := ∀ b : Circle, p (fun _ => b) = 1

theorem Neutral.reindex {U : Type} (h : Neutral p) (f : V → U) : Neutral (relabel f p) :=
  fun b => h b

theorem constant (X : List V) (b : Circle) : labels X (fun _ => b) = b ^ X.length := by
  induction X with
  | nil => simp
  | cons a X ih =>
    rw [labels_cons,List.length_cons,pow_succ',ContinuousMonoidHom.mul_apply,ih]
    rfl

theorem neutral {X Y : List V} (h : X.length = Y.length) :
    Neutral (labels X / labels Y) := by
  intro b
  change labels X (fun _ => b) / labels Y (fun _ => b) = 1
  rw [constant,constant,h,div_self']

theorem Neutral.forget (h : Neutral p) (z : V → Circle) (b : Circle) :
    p (fun i => z i / b) = p z := by
  change p (z / (fun _ => b)) = p z
  rw [map_div,h,div_one]

def test (p : XY.Charge V) (z : V → Circle) := XY.re (p z)

theorem continuous_test (p : XY.Charge V) : Continuous (test p) :=
  XY.continuous_re.comp (map_continuous p)

variable [Fintype V] [Fintype E] [DecidableEq V] (g : Bridge.Graph V E)
  (S : Finset V) {t : ℝ}

def ratio (p : XY.Charge V) (t : ℝ) :=
  (∫ z, test p z * tilt g S t z ∂XY.product V) / (∫ z, tilt g S t z ∂XY.product V)

def hard (p : XY.Charge V) :=
  XY.fourier (identify g (oneRoot S)).charge g.coupling (relabel (oneRoot S) p)

theorem ratio_eq (hp : Neutral p) (ht : 0 ≤ t) :
    ratio g S p t =
      XY.fourier (ghost g S ht).charge (ghost g S ht).coupling (relabel some p) := by
  have hm := (continuous_test p).fun_mul (tilt_continuous g S t)
  have he (z : Option V → Circle) :
      XY.re (relabel some p z) = test p (relative V z) :=
    congrArg XY.re (hp.forget (z ∘ some) (z none)).symm
  symm
  rw [ratio,XY.fourier,XY.coefficient,XY.partition]
  simp only [relative_full,he]
  exact congrArg₂ (· / ·) (integral_relative hm) (integral_relative (tilt_continuous g S t))

theorem hard_eq (hp : Neutral p) :
    hard g S p =
      pinned S (fun z => test p z * XY.angleWeight g.charge g.coupling 1 z) 1 /
      pinned S (XY.angleWeight g.charge g.coupling 1) 1 := by
  let H := XY.angleWeight g.charge g.coupling 1
  let fix := fixAngles S (1 : V → Circle)
  have hf : Continuous fix := continuous_curry _ (continuous_fixAngles _)
  have hw : Continuous fun z => H (fix z) := (XY.continuous_angleWeight _ _ _).comp hf
  have ha := ((continuous_test p).comp hf).fun_mul hw
  have he (z : Option V → Circle) : XY.re (relabel (oneRoot S) p z) =
      test p (fix (relative V z)) := by
    have h : fix (relative V z) = fun x => z (oneRoot S x) / z none := funext (at_vertex S z)
    rw [test,h]
    exact congrArg XY.re (hp.forget (z ∘ oneRoot S) (z none)).symm
  rw [hard,XY.fourier,XY.coefficient,XY.partition,pinned,pinned]
  simp only [relative_weight,he]
  exact congrArg₂ (· / ·) (integral_relative ha) (integral_relative hw)

theorem limit (hp : Neutral p) : Tendsto (ratio g S p) atTop (𝓝 (hard g S p)) := by
  have hw := XY.continuous_angleWeight g.charge g.coupling 1
  have hf := (continuous_test p).fun_mul hw
  have hv := pinned_pos S hw (fun _ => Real.exp_pos _) ((1 : V → Circle) ∘ id)
  rw [hard_eq _ _ hp]
  refine ((LayerBridge.Twist.tendsto_star S id 1 hf).div
    (LayerBridge.Twist.tendsto_star S id 1 hw) hv.ne').congr' ?_
  filter_upwards with t
  simp only [ratio,Pi.div_apply,div_div_div_cancel_right₀ (scale_pos S t).ne',tilt_eq,mul_assoc]

end Word
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
