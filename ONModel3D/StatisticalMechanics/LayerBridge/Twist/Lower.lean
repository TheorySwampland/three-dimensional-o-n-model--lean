module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Bounds
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Connection

/-! The aligned density ratio for a common-angle limit and the cost of
replacing the remaining angles by independent Haar variables,
os/vector/bridge.md, lines 54–59. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram
open XY (angleWeight continuous_angleWeight)

variable {I E K : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype K]
    {S T O : Finset I} {W V : (I → Circle) → ℝ} {J L : E → ℝ}

private theorem comparison_scalar {p p₀ z t v d d₀ R U : ℝ}
    (hp : 0 ≤ p) (hp₀ : 0 < p₀) (ht : 0 < t)
    (hl : v * t ≤ Real.exp U * d)
    (hr : d * p₀ ≤ d₀ * p) (hu : d₀ ≤ (Real.exp R * (p₀/z)) * t) :
    v ≤ Real.exp (U+R) * (p/z) := by
  apply le_of_mul_le_mul_right _ ht
  apply le_of_mul_le_mul_right _ hp₀
  calc
    _ ≤ Real.exp U * d * p₀ := mul_le_mul_of_nonneg_right hl hp₀.le
    _ = Real.exp U * (d * p₀) := mul_assoc _ _ _
    _ ≤ Real.exp U * ((Real.exp R * (p₀/z)) * t * p) :=
      mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_right hu hp)) (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_add]; ring

theorem lower_of_aligned (hd : Disjoint S T) (r : I → K)
    (q : E → XY.Charge I) (hJ : ∀ e, 0 ≤ J e) (a : I → Circle) {R U : ℝ}
    (hb : ∀ b, given S T (angleWeight q J 1) 1 b ≤
      Real.exp R * marginal S (angleWeight q J 1) 1)
    (ht : ∀ b : K → Circle, pinned T (angleWeight q J 1) 1 ≤
      Real.exp U * pinned T (angleWeight q J 1) (b ∘ r)) :
    wired S T (angleWeight q J 1) r a ≤ Real.exp (U+R) * marginal S (angleWeight q J 1) a := by
  have hc := continuous_angleWeight q J 1
  have hp (z) : 0 < angleWeight q J 1 z := Real.exp_pos _
  have hm := mul_pos (Real.exp_pos R) (marginal_pos S hc hp 1)
  exact comparison_scalar (pinned_pos S hc hp a).le (pinned_pos S hc hp 1)
    (pinned_pos T hc hp 1)
    (wired_le S T hc hp r a ht) (wired_ratio hd r q hJ a)
    (wiredMass_le_of_given S T hc hp r 1 hm.le (pinned_le T q hJ) hb)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
