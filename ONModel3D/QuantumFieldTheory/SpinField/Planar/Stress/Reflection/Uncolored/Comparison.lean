module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Flip
import Mathlib.Tactic.Ring

/-!
# Averaged lower bound on the conditional density

Factor out the observed edges before summing over possible transverse
signs. The aligned ratio bound for the original graph gives the price
of replacing the free interface by one perpendicular pin.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge LayerBridge.Twist MeasureTheory Filter

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S O T B : Finset V} {x y : E → V} {J L : E → ℝ} {C : ℝ} {q : V → V}
    {a : V → Circle}

theorem Boundary.pin_compare (h : Boundary S x y L B) (hL : 0 ≤ L) (hq : ∀ i ∈ S, q i ∈ S)
    (hd : Disjoint S T) (ha : Compatible B q a) :
    let W := graphWeight x y (outside S x y L)
    (∑ r, pinned S W (flip q r a)) * joint S T W 1 (fun _ => quarter) ≤
      pinned S W 1 * ∑ r, joint S T W (flip q r a) (fun _ => quarter) := by
  intro W
  rw [ha.reindex (pinned S W) (fun _ _ e => h.pin e),
    ha.reindex (fun z => joint S T W z (fun _ => quarter)) (fun _ _ e => h.pair e _ _)]
  exact Uncolored.pin_compare x y (outside_nonneg S x y hL) hq hd a

theorem aligned_ratio (hd : Disjoint S T) (hL : 0 ≤ L)
    (h : PinBound (graphWeight x y L) S T C) :
    let W := graphWeight x y L
    let U := graphWeight x y (outside S x y L)
    pinned S U 1 / (∫ z, W z ∂XY.product V) ≤
      C * (joint S T U 1 (fun _ => quarter) / pinned T W (fun _ => quarter)) := by
  intro W U
  have he := given_one_lower hd hL h
  rw [marginal, given, pinned_split S x y L, joint_split S x y L,
    mul_div_assoc, mul_div_assoc, mul_left_comm] at he
  exact le_of_mul_le_mul_left he (graphWeight_pos _ _ _ _)

private theorem compare_ratios {p q r s u v C : ℝ} (hr : 0 < r)
    (hu : 0 < u) (hq : 0 ≤ q)
    (hp : p * r ≤ s * q) (hc : s / u ≤ C * (r / v)) : p / u ≤ C * (q / v) := by
  apply le_of_mul_le_mul_right _ hr
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right hp hu.le).trans
    ((show s * q / u = s / u * q from (div_mul_eq_mul_div _ _ _).symm).le.trans
      ((mul_le_mul_of_nonneg_right hc hq).trans_eq (by ring)))

theorem Boundary.lower_sum (h : Boundary S x y L B) (hL : 0 ≤ L) (hq : ∀ i ∈ S, q i ∈ S)
    (hd : Disjoint S T) (ha : Compatible B q a) (hp : PinBound (graphWeight x y L) S T C) :
    let W := graphWeight x y L
    let U := graphWeight x y (outside S x y L)
    (∑ r, pinned S U (flip q r a)) / (∫ z, W z ∂XY.product V) ≤
      C * ((∑ r, joint S T U (flip q r a) (fun _ => quarter)) / pinned T W (fun _ => quarter)) := by
  intro W U
  exact compare_ratios
    (pinned_pos (S ∪ T) (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _) _)
    (total_pos (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _))
    (Finset.sum_nonneg fun _ _ => (pinned_pos (S ∪ T)
      (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _) _).le)
    (h.pin_compare hL hq hd ha) (aligned_ratio hd hL hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end
