module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Shield
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Graph

/-! Given the interface, the conditional law in the core depends only
on the retained graph, os/vector/bridge.md, lines 54–59, and
ising-ii/prism/joint.md, lines 79–97. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

variable {I E : Type} [Fintype E]

theorem graphWeight_add (x y : E → I) (J L : E → ℝ) (z : I → Circle) :
    graphWeight x y (J + L) z = graphWeight x y J z * graphWeight x y L z := by
  simp only [graphWeight, Pi.add_apply, add_mul, Finset.sum_add_distrib, Real.exp_add]

theorem graphWeight_pos (x y : E → I) (J : E → ℝ) (z : I → Circle) :
    0 < graphWeight x y J z := Real.exp_pos _

theorem graphWeight_congr (x y : E → I) (J : E → ℝ) {z w : I → Circle}
    (h : ∀ e, J e ≠ 0 → z (x e) = w (x e) ∧ z (y e) = w (y e)) :
    graphWeight x y J z = graphWeight x y J w := by
  unfold graphWeight
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : J e = 0
  · simp only [he, zero_mul]
  · rw [(h e he).1, (h e he).2]

variable [Fintype I] [DecidableEq I] {S T O : Finset I}

theorem given_graph (x y : E → I) (hS : S ⊆ O) (hd : Disjoint O T) (J L : E → ℝ)
    (hi : ∀ e, L e ≠ 0 → x e ∈ O ∪ T ∧ y e ∈ O ∪ T)
    (ho : ∀ e, x e ∈ O ∨ y e ∈ O → L e = J e) (a b : I → Circle) :
    given S T (graphWeight x y J) a b = given S T (graphWeight x y L) a b := by
  refine given_eq_of_split hS hd (continuous_graphWeight x y L)
    (continuous_graphWeight x y (J - L)) (graphWeight_pos _ _ _) (graphWeight_pos _ _ _)
    ?_ ?_ ?_ a b
  · intro z
    rw [← graphWeight_add, add_sub_cancel]
  · intro z w hz
    exact graphWeight_congr x y L fun e he => ⟨hz _ (hi e he).1, hz _ (hi e he).2⟩
  · intro z w hz
    refine graphWeight_congr x y (J - L) fun e he => ?_
    have hn : ¬ (x e ∈ O ∨ y e ∈ O) :=
      fun h => he (sub_eq_zero.mpr (ho e h).symm)
    exact ⟨hz _ (fun h => hn (.inl h)), hz _ (fun h => hn (.inr h))⟩

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
