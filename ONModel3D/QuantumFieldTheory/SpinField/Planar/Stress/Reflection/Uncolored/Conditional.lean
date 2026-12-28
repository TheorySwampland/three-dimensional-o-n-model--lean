module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Conditional
import Mathlib.Tactic.Ring

/-!
# A perpendicular pin at the far end of the retained graph

The aligned observation gives a lower bound on its own conditional
density at a perpendicular pin. In the opposite direction, exchange
the observed and pinned sets and use the aligned maximum. The latter
comparison allows any ferromagnetic extension beyond the interface.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge LayerBridge.Twist MeasureTheory

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S O T : Finset V} {x y : E → V} {J L : E → ℝ} {C : ℝ}

theorem given_one_lower (hd : Disjoint S T) (hL : 0 ≤ L)
    (h : PinBound (graphWeight x y L) S T C) :
    marginal S (graphWeight x y L) 1 ≤
      C * given S T (graphWeight x y L) 1 (fun _ => quarter) := by
  have hc := continuous_graphWeight x y L
  have hp := graphWeight_pos x y L
  have hm : marginal S (graphWeight x y L) 1 ≤ given S T (graphWeight x y L) 1 1 := by
    refine marginal_le_of_given hd hc hp _ (fun b => ?_)
    rw [graphWeight_eq]
    exact given_max hd _ hL 1 b
  have ha (i) (hi : i ∈ S) : fixAngles S 1 (fun _ => quarter) i = 1 := by simp [fixAngles, hi]
  have hb (i) (hi : i ∈ T) : fixAngles S 1 (fun _ => quarter) i = quarter :=
    ite_eq_right (Finset.disjoint_left.mp hd.symm hi)
  refine hm.trans ?_
  rw [given, given, pinned_graph_const, joint_one, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h _ ha hb) (pinned_pos T hc hp 1).le

private theorem swap_given_one (hd : Disjoint S T) (W : (V → Circle) → ℝ)
    (hc : Continuous W) (hp : ∀ z, 0 < W z) (h : given S T W 1 1 ≤ C * marginal S W 1) :
    given T S W 1 1 ≤ C * marginal T W 1 := by
  rw [given, marginal, ← mul_div_assoc, div_le_div_iff₀ (pinned_pos T hc hp 1)
    (total_pos hc hp)] at h
  rw [given, joint_comm hd.symm, marginal, ← mul_div_assoc,
    div_le_div_iff₀ (pinned_pos S hc hp 1) (total_pos hc hp)]
  exact h.trans_eq (by ring)

theorem given_one_upper (H : Separates x y J L S O T) (hC : 0 ≤ C)
    (h : PinBound (graphWeight x y L) S T C) :
    given S T (graphWeight x y J) 1 1 ≤ C * marginal S (graphWeight x y J) 1 := by
  refine (given_le H hC h 1).trans (mul_le_mul_of_nonneg_left ?_ hC)
  simp only [graphWeight_eq]
  exact marginal_one_le _ _ H.nonneg H.le

theorem given_constant_upper (H : Separates x y J L S O T) (hC : 0 ≤ C)
    (h : PinBound (graphWeight x y L) S T C) (a : V → Circle) (b : Circle) :
    given S T (graphWeight x y L) a (fun _ => b) ≤ C * marginal S (graphWeight x y J) a := by
  let W := graphWeight x y J
  have hd := Disjoint.mono_left H.observed H.disjoint
  have hc := continuous_graphWeight x y J
  have hp := graphWeight_pos x y J
  have hu : given T S W (fun _ => b) a ≤ given T S W 1 1 := by
    unfold W
    rw [graphWeight_eq]
    exact given_max hd.symm _ (H.nonneg.trans H.le) _ _
  have hg := hu.trans (swap_given_one hd W hc hp (given_one_upper H hC h))
  rw [given, joint_comm hd.symm, marginal, ← mul_div_assoc,
    div_le_div_iff₀ (pinned_pos S hc hp a) (total_pos hc hp)] at hg
  rw [← given_graph x y H.observed H.disjoint J L H.inside H.outside,
    given, pinned_graph_const, marginal, ← mul_div_assoc,
    div_le_div_iff₀ (pinned_pos T hc hp 1) (total_pos hc hp)]
  exact hg.trans_eq (by unfold W; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end
