module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Aligned
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Isolation
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Cost
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Lower

/-! Compare an arbitrary graph law against a free subgraph and against
that same subgraph with a common independent angle per interface group.
The two errors are Dirichlet energies, os/vector/bridge.md, lines 50–59. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram
open XY (angleWeight continuous_angleWeight)

variable {I E K : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype K]
    {S T O : Finset I} {W V : (I → Circle) → ℝ} {J L : E → ℝ}

/-- The geometric support conditions on the subgraph. -/
structure Separates (x y : E → I) (J L : E → ℝ) (S O T : Finset I) : Prop where
  observed : S ⊆ O
  disjoint : Disjoint O T
  nonneg : 0 ≤ L
  le : L ≤ J
  inside : ∀ e, L e ≠ 0 → x e ∈ O ∪ T ∧ y e ∈ O ∪ T
  outside : ∀ e, x e ∈ O ∨ y e ∈ O → L e = J e

variable {x y : E → I} {R U : ℝ}

namespace Separates

variable (H : Separates x y J L S O T)
include H

theorem conditional (t : I → ℝ) (hs : ∀ i ∈ S, t i = 0)
    (ht : ∀ i ∈ T, t i = Real.pi / 2)
    (he : (∑ e, L e * (t (x e) - t (y e))^2) / 2 ≤ R) (b : I → Circle) :
    given S T (graphWeight x y J) 1 b ≤ Real.exp R * marginal S (graphWeight x y L) 1 := by
  have hd := Disjoint.mono_left H.observed H.disjoint
  rw [given_graph x y H.observed H.disjoint J L H.inside H.outside]
  refine le_trans (b := given S T (graphWeight x y L) 1 1) ?_ ?_
  · rw [graphWeight_eq]
    exact given_max hd _ H.nonneg _ _
  have hc := continuous_graphWeight x y L
  have hp := graphWeight_pos x y L
  rw [given, joint_one, marginal, ← mul_div_assoc,
    div_le_div_iff₀ (pinned_pos T hc hp 1) (total_pos hc hp),mul_comm _ (∫ z, _ ∂_),
    mul_assoc]
  exact graph_cost_le x y H.nonneg hd t hs ht he

theorem upper (t : I → ℝ) (hs : ∀ i ∈ S, t i = 0)
    (ht : ∀ i ∈ T, t i = Real.pi / 2)
    (he : (∑ e, L e * (t (x e) - t (y e))^2) / 2 ≤ R) (a : I → Circle) :
    marginal S (graphWeight x y J) a ≤ Real.exp R * marginal S (graphWeight x y L) a := by
  have hb := H.conditional t hs ht he
  simp only [graphWeight_eq] at hb ⊢
  exact marginal_le (Disjoint.mono_left H.observed H.disjoint) _ H.nonneg H.le a hb

theorem lower (r : I → K) (t : I → ℝ) (hs : ∀ i ∈ S, t i = 0)
    (ht : ∀ i ∈ T, t i = Real.pi / 2)
    (he : (∑ e, L e * (t (x e) - t (y e))^2) / 2 ≤ R)
    (hu : ∀ b : K → Circle, ∃ f : I → ℝ, (∀ i ∈ T, Circle.exp (f i) = b (r i)) ∧
      (∑ e, J e * (f (x e) - f (y e))^2) / 2 ≤ U) (a : I → Circle) :
    wired S T (graphWeight x y L) r a ≤ Real.exp (U+R) * marginal S (graphWeight x y J) a := by
  have hJ : 0 ≤ J := H.nonneg.trans H.le
  have hb (b : I → Circle) :
      given S T (graphWeight x y J) 1 b ≤ Real.exp R * marginal S (graphWeight x y J) 1 := by
    refine (H.conditional t hs ht he b).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    simp only [graphWeight_eq]
    exact marginal_one_le _ _ H.nonneg H.le
  have hc (b : K → Circle) : pinned T (graphWeight x y J) 1 ≤
      Real.exp U * pinned T (graphWeight x y J) (b ∘ r) := by
    obtain ⟨f,hf,hg⟩ := hu b
    have hi := pinned_graph_gradient T x y hJ f
    rw [pinned_congr T _ (a := fun i => Circle.exp (f i)) (b := b ∘ r) hf] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hg)
      (pinned_pos _ (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _) _).le)
  have hw : wired S T (graphWeight x y J) r a = wired S T (graphWeight x y L) r a :=
    integral_congr_ae (ae_of_all _ fun _ =>
      given_graph x y H.observed H.disjoint J L H.inside H.outside a _)
  rw [← hw]
  simp only [graphWeight_eq] at hb hc ⊢
  exact lower_of_aligned (Disjoint.mono_left H.observed H.disjoint) r _ hJ a hb hc

end Separates

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
