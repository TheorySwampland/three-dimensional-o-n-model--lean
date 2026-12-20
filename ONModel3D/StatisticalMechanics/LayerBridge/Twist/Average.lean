module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Test

/-! The free and independent common-angle bounds for nonnegative local tests,
os/vector/bridge.md, lines 50–61. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram
open XY (angleWeight continuous_angleWeight)

variable {I E K : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype K]
    {S T O : Finset I} {W V : (I → Circle) → ℝ} {J L : E → ℝ}
variable {F : (I → Circle) → ℝ} {x y : E → I} {R U : ℝ}

omit [DecidableEq I] in
theorem compare_integrals {m : Measure (I → Circle)} [IsFiniteMeasure m]
    {A B : (I → Circle) → ℝ}
    (ha : Continuous A) (hb : Continuous B) (hf : Continuous F)
    (hp : ∀ z, 0 ≤ F z) (h : ∀ z, A z ≤ R * B z) :
    (∫ z, F z * A z ∂m) ≤ R * ∫ z, F z * B z ∂m := by
  rw [← integral_const_mul]
  refine integral_mono
    ((hf.fun_mul ha).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hf.fun_mul hb).const_mul R).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun z => ?_)
  rw [mul_left_comm R]
  exact mul_le_mul_of_nonneg_left (h z) (hp z)

namespace Separates

variable (H : Separates x y J L S O T)
include H

theorem average_le (t : I → ℝ) (hs : ∀ i ∈ S, t i = 0)
    (ht : ∀ i ∈ T, t i = Real.pi / 2)
    (he : (∑ e, L e * (t (x e) - t (y e))^2) / 2 ≤ R)
    (hf : Continuous F) (hp : ∀ z, 0 ≤ F z)
    (hd : ∀ z w, (∀ i ∈ S, z i = w i) → F z = F w) :
    average (graphWeight x y J) F ≤ Real.exp R * average (graphWeight x y L) F := by
  have hJ := continuous_graphWeight x y J
  have hL := continuous_graphWeight x y L
  rw [← integral_marginal hJ hf hd,← integral_marginal hL hf hd]
  exact compare_integrals (continuous_marginal S hJ) (continuous_marginal S hL)
    hf hp (H.upper t hs ht he)

theorem connected_le (r : I → K) (t : I → ℝ) (hs : ∀ i ∈ S, t i = 0)
    (ht : ∀ i ∈ T, t i = Real.pi / 2)
    (he : (∑ e, L e * (t (x e) - t (y e))^2) / 2 ≤ R)
    (hu : ∀ b : K → Circle, ∃ f : I → ℝ, (∀ i ∈ T, Circle.exp (f i) = b (r i)) ∧
      (∑ e, J e * (f (x e) - f (y e))^2) / 2 ≤ U)
    (hf : Continuous F) (hp : ∀ z, 0 ≤ F z)
    (hd : ∀ z w, (∀ i ∈ S, z i = w i) → F z = F w) :
    connected T (graphWeight x y L) F r ≤ Real.exp (U+R) * average (graphWeight x y J) F := by
  have hJ := continuous_graphWeight x y J
  have hL := continuous_graphWeight x y L
  have hpos := graphWeight_pos x y L
  rw [← integral_marginal hJ hf hd,← integral_wired (H.disjoint.mono_left H.observed) hL hpos hf hd]
  exact compare_integrals (continuous_wired S T hL hpos r) (continuous_marginal S hJ)
    hf hp (H.lower r t hs ht he hu)

end Separates

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
