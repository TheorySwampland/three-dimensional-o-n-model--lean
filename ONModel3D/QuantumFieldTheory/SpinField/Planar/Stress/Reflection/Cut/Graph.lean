module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Average
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Definition

/-!
# Deleting bonds around separated XY observations

The comparison uses the ratio of aligned to orthogonally pinned
partition functions on the retained components. No Dirichlet-energy
bound is substituted for this ratio.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {S O T : Finset I} {x y : E → I} {J L : E → ℝ} {C : ℝ}

/-- The factor for one pair of pinning sets. The two pins are at right
angles. Costs for disjoint components will be multiplied. -/
def PinBound (W : (I → Circle) → ℝ) (S T : Finset I) (C : ℝ) : Prop :=
  ∀ a : I → Circle, (∀ i ∈ S, a i = 1) → (∀ i ∈ T, a i = quarter) →
    pinned (S ∪ T) W 1 ≤ C * pinned (S ∪ T) W a

theorem PinBound.aligned (hd : Disjoint S T) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (h : PinBound (graphWeight x y L) S T C) :
    let W := graphWeight x y L
    (∫ z, W z ∂XY.product I) * pinned (S ∪ T) W 1 ≤
      C * (pinned S W 1 * pinned T W 1) := by
  let a : I → Circle := fun i => if i ∈ T then quarter else 1
  have hs (i : I) (hi : i ∈ S) : a i = 1 := ite_eq_right (Finset.disjoint_left.mp hd hi)
  have ht (i : I) (hi : i ∈ T) : a i = quarter := ite_eq_left hi
  have ho := pinned_opposite x y hL hd a hs ht
  dsimp only at ho
  rw [pinned_graph_const] at ho
  have hw := total_pos (continuous_graphWeight x y L) (graphWeight_pos _ _ _)
  refine (mul_le_mul_of_nonneg_left (h a hs ht) hw.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ho hC

/-- Conditional coordinates at the interface are eliminated by alignment. -/
theorem given_le (H : Separates x y J L S O T) (hC : 0 ≤ C)
    (h : PinBound (graphWeight x y L) S T C) (b : I → Circle) :
    given S T (graphWeight x y J) 1 b ≤ C * marginal S (graphWeight x y L) 1 := by
  have hd := Disjoint.mono_left H.observed H.disjoint
  rw [given_graph x y H.observed H.disjoint J L H.inside H.outside]
  refine le_trans (b := given S T (graphWeight x y L) 1 1) ?_ ?_
  · rw [graphWeight_eq]
    exact given_max hd _ H.nonneg _ _
  have hc := continuous_graphWeight x y L
  have hp := graphWeight_pos x y L
  rw [given, joint_one, marginal, ← mul_div_assoc,
    div_le_div_iff₀ (pinned_pos T hc hp 1) (total_pos hc hp), mul_comm _ (∫ z, _ ∂_),
    mul_assoc]
  exact h.aligned hd H.nonneg hC

/-- Pointwise domination of the actual marginal by that of the cut graph. -/
theorem marginal_upper (H : Separates x y J L S O T) (hC : 0 < C)
    (h : PinBound (graphWeight x y L) S T C) (a : I → Circle) :
    marginal S (graphWeight x y J) a ≤ C * marginal S (graphWeight x y L) a := by
  have hb := given_le H hC.le h
  simp only [graphWeight_eq] at hb ⊢
  simpa only [Real.exp_log hC] using
    (marginal_le (R := Real.log C) (Disjoint.mono_left H.observed H.disjoint) _
      H.nonneg H.le a (by simpa only [Real.exp_log hC] using hb))

theorem average_upper (H : Separates x y J L S O T) (hC : 0 < C)
    (h : PinBound (graphWeight x y L) S T C)
    {F : (I → Circle) → ℝ} (hf : Continuous F) (hp : ∀ z, 0 ≤ F z)
    (hd : ∀ z w, (∀ i ∈ S, z i = w i) → F z = F w) :
    Twist.average (graphWeight x y J) F ≤ C * Twist.average (graphWeight x y L) F := by
  have hJ := continuous_graphWeight x y J
  have hL := continuous_graphWeight x y L
  rw [← integral_marginal hJ hf hd, ← integral_marginal hL hf hd]
  exact compare_integrals (continuous_marginal S hJ) (continuous_marginal S hL)
    hf hp (marginal_upper H hC h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate
end
