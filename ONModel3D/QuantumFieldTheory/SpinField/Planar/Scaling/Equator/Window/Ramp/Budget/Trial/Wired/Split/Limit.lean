module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Split.Cover
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Pin
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Ghost

/-! The normalized angular reading with an axial field tends to
the pinned second harmonic. This holds separately on the full support
and on every union of two patches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Split

open Filter MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian
open Thermal.Ring.Patch (field)
open Thermal.Length.Weak (ghost)
open FixedCenter.Large.Plane (charge)
open LayerBridge.Twist (pinned pinned_pos scale_pos)
open Susceptibility.Average.Rotor (relative integral_relative)
open scoped Topology

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype I]
    (G : Bridge.Graph V E) (x : V) (S : Finset V)

def soft (t : ℝ) :=
  XY.fourier (charge G.left G.right) (Sum.elim G.coupling (field S t)) (XY.evaluation x ^ 2)

def hard :=
  pinned S (fun z => XY.re (z x ^ 2) * XY.angleWeight G.charge G.coupling 1 z) 1 /
    pinned S (XY.angleWeight G.charge G.coupling 1) 1

omit [Fintype V] [DecidableEq V] in
private theorem continuous_square :
    Continuous (fun z : V → Circle => XY.re (z x ^ 2)) :=
  XY.continuous_re.comp ((continuous_apply x).pow 2)

theorem soft_eq {t : ℝ} (ht : 0 ≤ t) :
    soft G x S t = second G (field_nonneg S ht) x := by
  let H := XY.angleWeight (charge G.left G.right) (Sum.elim G.coupling (field S t)) 1
  have hw : Continuous H := XY.continuous_angleWeight _ _ _
  have ha := (continuous_square x).fun_mul hw
  have he (z : Option V → Circle) :
      ((XY.evaluation (some x) / XY.evaluation none : XY.Charge (Option V)) ^ 2) z =
        (relative V z x) ^ 2 := rfl
  symm
  change XY.fourier (ghost G S ht).charge (ghost G S ht).coupling _ = _
  rw [soft,XY.fourier,XY.coefficient,XY.partition,XY.fourier,XY.coefficient,XY.partition]
  simp only [Thermal.Length.Weak.relative_full,he]
  exact congrArg₂ (· / ·) (integral_relative ha) (integral_relative hw)

theorem limit : Tendsto (soft G x S) atTop (𝓝 (hard G x S)) := by
  have hw := XY.continuous_angleWeight G.charge G.coupling 1
  have hv := pinned_pos S hw (fun _ => Real.exp_pos _) ((1 : V → Circle) ∘ id)
  refine ((LayerBridge.Twist.tendsto_star S id 1 ((continuous_square x).fun_mul hw)).div
    (LayerBridge.Twist.tendsto_star S id 1 hw) hv.ne').congr' ?_
  filter_upwards with t
  simp only [soft,XY.fourier,XY.coefficient,XY.partition,Pi.div_apply,
    div_div_div_cancel_right₀ (scale_pos S t).ne',Thermal.Ring.Patch.factor,mul_assoc]
  rfl

theorem hard_cover (F : I → Finset V)
    (hF : ∀ i, F i ⊆ S) (hc : ∀ y ∈ S, ∃ i, y ∈ F i) :
    hard G x S ≤ ∑ i, ∑ j, hard G x (F i ∪ F j) := by
  refine le_of_tendsto_of_tendsto (limit G x S)
    (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      limit G x (F i ∪ F j)) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp_rw [soft_eq _ _ _ ht]
  exact cover_field G x S F hF hc ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Split
end
