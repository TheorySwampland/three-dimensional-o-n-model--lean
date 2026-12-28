module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Pin
import Mathlib.Tactic.Linarith

/-! Arbitrary deletion of bonds with both ends among the second group of pins.
The surviving graph determines the cost, quadratic in its cross response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Tube

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory NonGaussian Filter
open scoped Topology

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
  {S T : Finset I} {x y : E → I} {J L : E → ℝ} {C : ℝ}

theorem marginal_upper (hd : Disjoint S T) (hL : 0 ≤ L) (hJ : L ≤ J)
    (hcut : ∀ e, L e ≠ J e → x e ∈ T ∧ y e ∈ T)
    (hC : ∀ t : ℝ, 0 < t → Angle.cross x y L (Angle.pinField S t) (Angle.pinField T t) ≤ C)
    (a : I → Circle) :
    marginal S (graphWeight x y J) a ≤
      Real.exp (2 * C ^ 2) * marginal S (graphWeight x y L) a := by
  obtain ⟨K, hk, hp, _⟩ := Hole.pin_profile hL hd hC
  exact marginal_le_of_wired hd hL hJ hcut (wired_upper hd hL hp hk) a

private theorem exp_small (h : 0 ≤ C) (hc : C ≤ 1 / 4) :
    Real.exp (2 * C ^ 2) ≤ 1 + 8 * C ^ 2 := by
  have h₁ : 2 * C ^ 2 ≤ 1 / 2 := by nlinarith
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(2 * C ^ 2)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (-(2 * C ^ 2))) (by positivity))
  nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg C), sq_nonneg C]

theorem marginal_upper_small (hd : Disjoint S T) (hL : 0 ≤ L) (hJ : L ≤ J)
    (hcut : ∀ e, L e ≠ J e → x e ∈ T ∧ y e ∈ T)
    (hC : ∀ t : ℝ, 0 < t → Angle.cross x y L (Angle.pinField S t) (Angle.pinField T t) ≤ C)
    (hc : C ≤ 1 / 4) (a : I → Circle) :
    marginal S (graphWeight x y J) a ≤
      (1 + 8 * C ^ 2) * marginal S (graphWeight x y L) a := by
  obtain ⟨K, hk, hp, _⟩ := Hole.pin_profile hL hd hC
  refine (marginal_upper hd hL hJ hcut hC a).trans ?_
  exact mul_le_mul_of_nonneg_right (exp_small (hp.nonneg.trans hk) hc)
    (marginal_pos _ (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _) a).le

theorem orthogonal_ratio (hd : Disjoint S T) (hL : 0 ≤ L) :
    let W := graphWeight x y L
    joint S T W 1 (fun _ => quarter) / (∫ z, W z ∂XY.product I) ≤
      marginal S W 1 * marginal T W 1 := by
  intro W
  let a := fixAngles S (1 : I → Circle) (fun _ => quarter)
  have hs (i : I) (hi : i ∈ S) : a i = 1 := ite_eq_left hi
  have ht (i : I) (hi : i ∈ T) : a i = quarter :=
    ite_eq_right (Finset.disjoint_left.mp hd.symm hi)
  have ho := pinned_opposite x y hL hd a hs ht
  dsimp only at ho
  rw [pinned_graph_const] at ho
  have hz := total_pos (continuous_graphWeight x y L) (graphWeight_pos _ _ _)
  rw [marginal, marginal, div_mul_div_comm, ← div_div]
  apply div_le_div_of_nonneg_right _ hz.le
  exact (le_div_iff₀ hz).mpr ((mul_comm _ _).trans_le ho)

theorem paired_upper (hd : Disjoint S T) (hL : 0 ≤ L)
    (hC : ∀ t : ℝ, 0 < t → Angle.cross x y L (Angle.pinField S t) (Angle.pinField T t) ≤ C)
    (z : Circle) :
    let W := graphWeight x y L
    (joint S T W 1 (fun _ => z) + joint S T W 1 (fun _ => -z)) / (∫ w, W w ∂XY.product I) ≤
      2 * (Real.exp (2 * C ^ 2) * (marginal S W 1 * marginal T W 1)) := by
  obtain ⟨K, hk, hp, _⟩ := Hole.pin_profile hL hd hC
  intro W
  have hz := total_pos (continuous_graphWeight x y L) (graphWeight_pos _ _ _)
  refine (div_le_div_of_nonneg_right (pair_upper hp hk z) hz.le).trans ?_
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (orthogonal_ratio hd hL) (Real.exp_pos _).le) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Tube
end
