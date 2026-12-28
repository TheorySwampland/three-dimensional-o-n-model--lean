module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Condition
import Mathlib.Tactic.Ring

/-! One signed endpoint against an even pin, with the rotation
cost as the sole quantitative input. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Affinity

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ}
    {W : (V → Circle) → ℝ}

variable {q : V → V}

theorem from_axis (hd : Disjoint S T) (hJ : 0 ≤ J)
    (hor : Rotates S T (graphWeight x y J) L) (hq : ∀ i ∈ S, q i ∈ S)
    {D K : ℝ} (hD : 0 ≤ D)
    (hh : pinned S (graphWeight x y J) 1 * K ≤
      Real.exp (2*L) * (joint S T (graphWeight x y J) 1 (fun _ => quarter) * D))
    (a : V → Circle) (z : Circle) :
    let W := graphWeight x y J
    (∑ r, pinned S W (orient q a r)) * K ≤
      Real.exp (3*L) * ((∑ r, even S T W (orient q a r) (fun _ => z)) * D) := by
  intro W
  have hp (b : V → Circle) : 0 < pinned S W b :=
    pinned_pos S (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _) b
  have hs : 0 ≤ ∑ r, pinned S W (orient q a r) :=
    Finset.sum_nonneg fun r _ => (hp _).le
  have he : (∑ r, joint S T W (orient q a r) (fun _ => quarter)) ≤
      Real.exp (L) * ∑ r, even S T W (orient q a r) (fun _ => z) := by
    unfold W
    rw [← Orthogonal.even_quarter,Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => hor.compare (orient q a r) quarter z
  have hm := (pin_compare x y hJ hq hd a).trans
    (mul_le_mul_of_nonneg_left he (hp 1).le)
  have h₁ := mul_le_mul_of_nonneg_left hh hs
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hD)
    (Real.exp_pos (2*L)).le
  rw [show 3*L = 2*L + L by ring,Real.exp_add]
  apply le_of_mul_le_mul_left _ (hp 1)
  refine Eq.trans_le ?_ (h₁.trans (Eq.trans_le ?_ (h₂.trans_eq ?_))) <;>
    unfold W <;> ring

theorem upper_outside (hd : Disjoint S T) (hJ : 0 ≤ J)
    (hL : 0 ≤ L)
    (hor : Rotates S T (graphWeight x y J) L) (a : V → Circle) (z : Circle) :
    let W := graphWeight x y J
    let U := graphWeight x y (outside S x y J)
    even S T U a (fun _ => z) * (∫ w, W w ∂XY.product V) ≤
      Real.exp (3*L) * (pinned S U a * pinned T W 1) := by
  have h := pin_upper hd hJ hL hor a z
  dsimp only at h
  rw [Orthogonal.split_even,pinned_split S x y J,mul_assoc,mul_assoc _ (pinned S _ a),
    mul_left_comm (Real.exp _)] at h
  exact le_of_mul_le_mul_left h (graphWeight_pos _ _ _ _)

theorem single (hd : Disjoint S T) (hJ : 0 ≤ J) (hL : 0 ≤ L)
    (hor : Rotates S T (graphWeight x y J) L) : Condition S T x y J L := by
  intro q hq a z W U P Q
  have h := (reference hd hJ hL hor).2
  constructor
  · unfold P Q
    rw [Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => upper_outside hd hJ hL hor (orient q a r) z
  rw [pinned_split S x y J,joint_split S x y J,mul_assoc,mul_assoc _ (joint S T _ _ _),
    mul_left_comm (Real.exp _)] at h
  have ht : 0 < ∫ w, W w ∂XY.product V :=
    total_pos (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _)
  exact from_axis hd (outside_nonneg S x y hJ) hor.outside hq ht.le
    (le_of_mul_le_mul_left h (graphWeight_pos _ _ _ _)) a z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin
