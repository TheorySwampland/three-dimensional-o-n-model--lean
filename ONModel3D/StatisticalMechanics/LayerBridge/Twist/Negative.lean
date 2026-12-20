module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Independent
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Focus

/-! Orthogonal pinning, ising-ii/annulus/twist.md, lines 99–110.
The product of the two peak normalizations is the joint normalization. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open Filter MeasureTheory PhaseDiagram

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {J : E → ℝ} {S T : Finset I}

theorem pinned_opposite (x y : E → I) (hJ : 0 ≤ J) (hd : Disjoint S T)
    (a : I → Circle) (hs : ∀ i ∈ S, a i = 1) (ht : ∀ i ∈ T, a i = quarter) :
    let W := graphWeight x y J
    (∫ z, W z ∂XY.product I) * pinned (S ∪ T) W a ≤
      pinned S W 1 * pinned T W (fun _ => quarter) := by
  intro W
  have hc : Continuous W := continuous_graphWeight x y J
  refine le_of_tendsto_of_tendsto
    ((tendsto_kernel (S ∪ T) a hc).const_mul (∫ z, W z ∂XY.product I))
    ((tendsto_kernel S 1 hc).mul (tendsto_kernel T (fun _ => quarter) hc)) ?_
  refine Eventually.of_forall fun n => ?_
  have he (z : I → Circle) :
      kernel (S ∪ T) a n z = peak S 1 n z * peak T quarter n z := by
    rw [kernel, Finset.prod_union hd]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => by rw [hs i hi])
      (Finset.prod_congr rfl fun i hi => by rw [ht i hi])
  have hp := div_le_div_of_nonneg_right (peak_opposite x y hJ S T n)
    (kernel_integral_pos (S ∪ T) a n).le
  simp only [he, integral_peak_mul hd] at hp ⊢
  rw [div_mul_div_comm, ← mul_div_assoc]
  exact hp

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
