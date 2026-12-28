module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Graph

/-!
# Upper bound with an aligned exterior

Bayes' formula exchanges the two conditioning sets. In the reversed
direction the pointwise maximum occurs at aligned angles.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {S T : Finset I} {x y : E → I} {J : E → ℝ} {C : ℝ}

theorem given_aligned (hd : Disjoint S T) (hJ : 0 ≤ J) (hC : 0 ≤ C)
    (h : PinBound (graphWeight x y J) S T C) (a : I → Circle) :
    given S T (graphWeight x y J) a 1 ≤ C * marginal S (graphWeight x y J) a := by
  let W := graphWeight x y J
  have hc := continuous_graphWeight x y J
  have hp := graphWeight_pos x y J
  have hu : given T S W 1 a ≤ given T S W 1 1 := by
    unfold W
    rw [graphWeight_eq]
    exact given_max hd.symm _ hJ 1 a
  have hh : given T S W 1 1 ≤ C * marginal T W 1 := by
    rw [given, joint_one, Finset.union_comm, marginal, ← mul_div_assoc,
      div_le_div_iff₀ (pinned_pos S hc hp 1) (total_pos hc hp), mul_comm _ (∫ z, _ ∂_),
      mul_assoc, mul_comm (pinned T _ _)]
    exact h.aligned hd hJ hC
  have hk := hu.trans hh
  rw [given, joint_comm hd.symm, marginal, ← mul_div_assoc,
    div_le_div_iff₀ (pinned_pos S hc hp a) (total_pos hc hp)] at hk
  rw [given, marginal, ← mul_div_assoc,
    div_le_div_iff₀ (pinned_pos T hc hp 1) (total_pos hc hp)]
  exact hk.trans_eq (by unfold W; ring)

theorem conditional_upper (hd : Disjoint S T) (hJ : 0 ≤ J) (hC : 0 ≤ C)
    (h : PinBound (graphWeight x y J) S T C)
    {F : (I → Circle) → ℝ} (hf : Continuous F) (hp : ∀ z, 0 ≤ F z)
    (hl : ∀ z w, (∀ i ∈ S, z i = w i) → F z = F w) :
    conditional T (graphWeight x y J) F 1 ≤ C * Twist.average (graphWeight x y J) F := by
  have hc := continuous_graphWeight x y J
  have hg : Continuous (fun z => given S T (graphWeight x y J) z 1) := by
    simp only [given, joint_comm hd]
    exact (continuous_joint T S hc 1).div_const _
  rw [← integral_given hd hc hf hl, ← integral_marginal hc hf hl]
  exact compare_integrals hg (continuous_marginal S hc) hf hp (given_aligned hd hJ hC h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate
end
