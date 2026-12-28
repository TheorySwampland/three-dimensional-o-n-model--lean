module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Rotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bracket the aligned partition by the perpendicular pin and the
free direction. Their ratio is controlled by even rotation alone. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Affinity

open Stress.Fixed.Construction.WallGate

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ}
    {W : (V → Circle) → ℝ}

theorem reference (hd : Disjoint S T) (hJ : 0 ≤ J) (hL : 0 ≤ L)
    (hor : Rotates S T (graphWeight x y J) L) :
    let W := graphWeight x y J
    let D := ∫ w, W w ∂XY.product V
    let Q := pinned S W 1 * pinned T W 1
    wiredMass S T W (fun _ => ()) 1 * D ≤ Real.exp (2*L) * Q ∧
      Q ≤ Real.exp (2*L) * (joint S T W 1 (fun _ => quarter) * D) := by
  intro W D Q
  have hw : Continuous W := continuous_graphWeight x y J
  have hp : ∀ w, 0 < W w := graphWeight_pos _ _ _
  have ht := total_pos hw hp
  have h : wiredMass S T W (fun _ => ()) 1 ≤
      Real.exp (2*L) * joint S T W 1 (fun _ => quarter) := by
    have hh := hor.lower hw quarter
    rw [quarter_eq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
      (pinned_pos _ hw hp _).le)
  constructor
  · have hs (i : V) (hi : i ∈ S) :
        fixAngles S 1 (fun _ => quarter) i = 1 := ite_eq_left hi
    have hq (i : V) (hi : i ∈ T) :
        fixAngles S 1 (fun _ => quarter) i = quarter :=
      ite_eq_right (Finset.disjoint_left.mp hd.symm hi)
    have ho := pinned_opposite x y hJ hd _ hs hq
    dsimp only at ho
    rw [pinned_graph_const] at ho
    refine (mul_le_mul_of_nonneg_right h ht.le).trans ?_
    rw [mul_assoc,mul_comm _ D]
    exact mul_le_mul_of_nonneg_left ho (Real.exp_pos _).le
  have hl := Tube.marginal_le_wired (x := x) (y := y) hd hJ
  rw [Tube.wired_eq_div,marginal,div_le_div_iff₀ ht (pinned_pos T hw hp 1)] at hl
  exact hl.trans ((mul_le_mul_of_nonneg_right h ht.le).trans_eq (mul_assoc ..))

theorem pin_upper (hd : Disjoint S T) (hJ : 0 ≤ J)
    (hL : 0 ≤ L)
    (hor : Rotates S T (graphWeight x y J) L) (a : V → Circle) (z : Circle) :
    let W := graphWeight x y J
    even S T W a (fun _ => z) * (∫ w, W w ∂XY.product V) ≤
      Real.exp (3*L) * (pinned S W a * pinned T W 1) := by
  intro W
  have hw : Continuous W := continuous_graphWeight x y J
  have hp : ∀ w, 0 < W w := graphWeight_pos _ _ _
  have ht := total_pos hw hp
  have h₁ : wiredMass S T W (fun _ => ()) a * pinned S W 1 ≤
      wiredMass S T W (fun _ => ()) 1 * pinned S W a := by
    unfold W
    rw [graphWeight_eq]
    exact wired_ratio hd _ _ hJ a
  have h₂ := (reference hd hJ hL hor).1
  have h₃ : wiredMass S T W (fun _ => ()) a * (∫ w, W w ∂XY.product V) ≤
      Real.exp (2*L) * (pinned S W a * pinned T W 1) := by
    apply le_of_mul_le_mul_right _ (pinned_pos S hw hp 1)
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right h₁ ht.le).trans ?_
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right h₂ (pinned_pos S hw hp a).le).trans_eq (by
      unfold W
      ring)
  refine (mul_le_mul_of_nonneg_right (hor.upper hw a z) ht.le).trans ?_
  rw [mul_assoc,show 3*L = L+2*L by ring,Real.exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin
