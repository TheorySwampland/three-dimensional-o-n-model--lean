module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Negative
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Graph

/-! Combine orthogonal pinning with the phase-gradient estimate,
ising-ii/annulus/twist.md, lines 99–125 and os/vector/bridge.md, lines 54–59. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open MeasureTheory PhaseDiagram

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {J : E → ℝ} {S T : Finset I}

theorem graph_cost (x y : E → I) (hJ : 0 ≤ J) (hd : Disjoint S T)
    (t : I → ℝ) (hs : ∀ i ∈ S, t i = 0) (ht : ∀ i ∈ T, t i = Real.pi / 2) :
    let W := graphWeight x y J
    (∫ z, W z ∂XY.product I) * pinned (S ∪ T) W 1 ≤
      Real.exp ((∑ e, J e * (t (x e) - t (y e)) ^ 2) / 2) *
        (pinned S W 1 * pinned T W 1) := by
  intro W
  have ho := pinned_opposite x y hJ hd (fun i => Circle.exp (t i))
    (fun i hi => by simp [hs i hi]) (fun i hi => by rw [ht i hi, quarter_exp])
  dsimp only at ho
  rw [pinned_graph_const] at ho
  have hp : 0 ≤ ∫ z, W z ∂XY.product I := integral_nonneg fun _ => (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (pinned_graph_gradient (S ∪ T) x y hJ t) hp).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ho (Real.exp_pos _).le

theorem graph_cost_le (x y : E → I) (hJ : 0 ≤ J) (hd : Disjoint S T)
    (t : I → ℝ) (hs : ∀ i ∈ S, t i = 0) (ht : ∀ i ∈ T, t i = Real.pi / 2)
    {R : ℝ} (hR : (∑ e, J e * (t (x e) - t (y e)) ^ 2) / 2 ≤ R) :
    let W := graphWeight x y J
    (∫ z, W z ∂XY.product I) * pinned (S ∪ T) W 1 ≤
      Real.exp R * (pinned S W 1 * pinned T W 1) := by
  intro W
  have hp (A : Finset I) : 0 < pinned A W 1 :=
    pinned_pos A (continuous_graphWeight x y J) (fun _ => Real.exp_pos _) 1
  exact (graph_cost x y hJ hd t hs ht).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hR) (mul_pos (hp S) (hp T)).le)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
