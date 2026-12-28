module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Split
import Mathlib.Tactic.Ring

/-! Remove the local factors of a one-sided signed record from
both the observation and its marginal. The other end and the
normalizing partition retain all the original interactions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored Stress.Fixed.Construction.WallGate

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T : Finset V} {x y : E → V} {J : E → ℝ} {δ : ℝ} {q : V → V}

theorem split_even (S T : Finset V) (x y : E → V) (J : E → ℝ) (a b : V → Circle) :
    even S T (graphWeight x y J) a b =
      graphWeight x y (inside S x y J) a * even S T (graphWeight x y (outside S x y J)) a b := by
  unfold even
  rw [joint_split,joint_split S x y J,← mul_add,mul_div_assoc]

theorem orbit_outside (hor : Orbit S T (graphWeight x y J) δ) :
    Orbit S T (graphWeight x y (outside S x y J)) δ := by
  refine ⟨hor.nonneg,?_,?_⟩
  · intro a b
    have h := hor.odd a b
    rw [joint_split S x y J,joint_split S x y J,← mul_sub,abs_mul,
      abs_of_pos (graphWeight_pos _ _ _ _),split_even,mul_left_comm] at h
    exact le_of_mul_le_mul_left h (graphWeight_pos _ _ _ _)
  intro a b z
  have h := hor.rotate a b z
  rw [split_even,split_even S T x y J,mul_left_comm] at h
  exact le_of_mul_le_mul_left h (graphWeight_pos _ _ _ _)

theorem upper_outside (hd : Disjoint S T) (hJ : 0 ≤ J)
    (hor : Orbit S T (graphWeight x y J) δ)
    (hc : ∀ t : ℝ, 0 < t → Angle.cross x y J (Angle.pinField S t) (Angle.pinField T t) ≤ δ)
    (a : V → Circle) (z : Circle) :
    let W := graphWeight x y J
    let U := graphWeight x y (outside S x y J)
    even S T U a (fun _ => z) * (∫ w, W w ∂XY.product V) ≤
      Real.exp (3*δ^2) * (pinned S U a * pinned T W 1) := by
  have h := pin_upper hd hJ hor hc a z
  dsimp only at h
  rw [split_even,pinned_split S x y J,mul_assoc,mul_assoc _ (pinned S _ a),
    mul_left_comm (Real.exp _)] at h
  exact le_of_mul_le_mul_left h (graphWeight_pos _ _ _ _)

theorem pin (hd : Disjoint S T) (hJ : 0 ≤ J)
    (hor : Orbit S T (graphWeight x y J) δ)
    (hc : ∀ t : ℝ, 0 < t → Angle.cross x y J (Angle.pinField S t) (Angle.pinField T t) ≤ δ)
    (hq : ∀ i ∈ S, q i ∈ S) (a : V → Circle) (z : Circle) :
    let W := graphWeight x y J
    let U := graphWeight x y (outside S x y J)
    let P := (∑ r, even S T U (orient q a r) (fun _ => z)) * ∫ w, W w ∂XY.product V
    let Q := (∑ r, pinned S U (orient q a r)) * pinned T W 1
    P ≤ Real.exp (3*δ^2) * Q ∧ Q ≤ Real.exp (3*δ^2) * P := by
  intro W U P Q
  constructor
  · unfold P Q
    rw [Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => upper_outside hd hJ hor hc (orient q a r) z
  have h := axis hd hJ hc
  dsimp only at h
  rw [pinned_split S x y J,joint_split S x y J,mul_assoc,mul_assoc _ (joint S T _ _ _),
    mul_left_comm (Real.exp _)] at h
  have ht : 0 < ∫ w, W w ∂XY.product V :=
    total_pos (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _)
  exact from_axis hd (outside_nonneg S x y hJ) (orbit_outside hor) hq ht.le
    (le_of_mul_le_mul_left h (graphWeight_pos _ _ _ _)) a z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal
