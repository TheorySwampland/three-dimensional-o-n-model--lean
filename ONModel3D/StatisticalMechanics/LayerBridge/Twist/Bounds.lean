module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Slice

/-! Integrate the bounds for fixed interface angles before comparing the
aligned observation. See os/vector/bridge.md, lines 50–59. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram
open XY (angleWeight continuous_angleWeight)

variable {I E K : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype K]
    {S T O : Finset I} {W V : (I → Circle) → ℝ} {J L : E → ℝ}

theorem marginal_le_of_given (hd : Disjoint S T) (hW : Continuous W)
    (hp : ∀ z, 0 < W z) (a : I → Circle) {c : ℝ} (hb : ∀ b, given S T W a b ≤ c) :
    marginal S W a ≤ c := by
  rw [marginal,div_le_iff₀ (total_pos hW hp),pinned_integral hd hW a,← integral_pinned_one T hW,
    ← integral_const_mul]
  refine integral_mono
    ((continuous_joint S T hW a).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((continuous_pinned T hW).const_mul c).integrable_of_hasCompactSupport (.of_compactSpace _))
    fun b => ?_
  exact (div_le_iff₀ (pinned_pos T hW hp b)).mp (hb b)

theorem wiredMass_le_of_given (S T : Finset I) (hW : Continuous W)
    (hp : ∀ z, 0 < W z) (r : I → K) (a : I → Circle) {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ b, pinned T W b ≤ pinned T W 1) (hb : ∀ b, given S T W a b ≤ c) :
    wiredMass S T W r a ≤ c * pinned T W 1 := by
  have hi := ((continuous_joint S T hW a).comp (continuous_comp_index r)
    ).integrable_of_hasCompactSupport (μ := XY.product K) (.of_compactSpace _)
  have he (b : K → Circle) : joint S T W a (b ∘ r) ≤ c * pinned T W 1 :=
    ((div_le_iff₀ (pinned_pos T hW hp _)).mp (hb _)).trans
      (mul_le_mul_of_nonneg_left (hu _) hc)
  exact (integral_mono hi (integrable_const _) he).trans_eq (by simp)

theorem marginal_ratio (S : Finset I) (q : E → XY.Charge I)
    (hL : ∀ e, 0 ≤ L e) (hJ : ∀ e, L e ≤ J e) (a : I → Circle) :
    marginal S (angleWeight q J 1) a * marginal S (angleWeight q L 1) 1 ≤
      marginal S (angleWeight q J 1) 1 * marginal S (angleWeight q L 1) a := by
  rw [marginal,marginal,marginal,marginal,div_mul_div_comm,div_mul_div_comm]
  exact div_le_div_of_nonneg_right (pinned_ratio S q hL hJ a) (mul_pos
    (XY.partition_pos q J 1) (XY.partition_pos q L 1)).le

theorem marginal_one_le (S : Finset I) (q : E → XY.Charge I)
    (hL : ∀ e, 0 ≤ L e) (hJ : ∀ e, L e ≤ J e) :
    marginal S (angleWeight q L 1) 1 ≤ marginal S (angleWeight q J 1) 1 := by
  rw [marginal,marginal]
  apply (div_le_div_iff₀ (XY.partition_pos q L 1) (XY.partition_pos q J 1)).mpr
  rw [mul_comm]
  exact integral_pinned_ratio S q hL hJ

theorem marginal_le (hd : Disjoint S T) (q : E → XY.Charge I)
    (hL : ∀ e, 0 ≤ L e) (hJ : ∀ e, L e ≤ J e) (a : I → Circle) {R : ℝ}
    (hb : ∀ b, given S T (angleWeight q J 1) 1 b ≤
      Real.exp R * marginal S (angleWeight q L 1) 1) :
    marginal S (angleWeight q J 1) a ≤ Real.exp R * marginal S (angleWeight q L 1) a := by
  have hm (u) := marginal_pos S (continuous_angleWeight q L 1) (fun _ => Real.exp_pos _) u
  have he := marginal_le_of_given hd (continuous_angleWeight q J 1) (fun _ => Real.exp_pos _) 1 hb
  apply le_of_mul_le_mul_right _ (hm 1)
  refine (marginal_ratio S q hL hJ a).trans ?_
  rw [mul_right_comm (Real.exp R)]
  exact mul_le_mul_of_nonneg_right he (hm a).le

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
