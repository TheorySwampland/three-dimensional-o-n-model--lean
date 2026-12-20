module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Wiring
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Extension

/-! Pass the aligned comparison from finite star couplings to common
angles, os/vector/bridge.md, lines 54–59, and ising-ii/prism/joint.md,
lines 79–97. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open Filter PhaseDiagram

variable {I E K : Type} [Fintype I] [Fintype E] [Fintype K] [DecidableEq I]
  {S T : Finset I} {J : E → ℝ}

theorem wired_ratio (hd : Disjoint S T) (r : I → K) (q : E → XY.Charge I)
    (hJ : ∀ e, 0 ≤ J e) (a : I → Circle) :
    wiredMass S T (XY.angleWeight q J 1) r a * pinned S (XY.angleWeight q J 1) 1 ≤
      wiredMass S T (XY.angleWeight q J 1) r 1 * pinned S (XY.angleWeight q J 1) a := by
  classical
  have ht := tendsto_wiredMass hd r (XY.continuous_angleWeight q J 1)
  refine le_of_tendsto_of_tendsto ((ht a).mul_const _) ((ht 1).mul_const _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
  have h0 : ∀ e, 0 ≤ starCoupling T J 0 e := Sum.rec hJ (fun _ => le_rfl)
  have hle : ∀ e, starCoupling T J 0 e ≤ starCoupling T J t e :=
    Sum.rec (fun _ => le_rfl) (fun _ => ht0)
  have hp := pinned_ratio (enlarge K S) (starCharge T r q) h0 hle (Sum.elim a 1)
  have he : (1 : I ⊕ K → Circle) = Sum.elim (1 : I → Circle) (1 : K → Circle) := by
    funext e
    cases e <;> rfl
  rw [he, pinned_star_zero hd, pinned_star_zero hd, pinned_star hd, pinned_star hd] at hp
  simp only [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hp (scale_pos T t).le

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
