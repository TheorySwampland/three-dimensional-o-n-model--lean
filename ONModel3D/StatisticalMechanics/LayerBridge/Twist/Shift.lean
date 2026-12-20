module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Gradient
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Restriction

/-! Change of variables on the unpinned angles and the cost of extending
a pinned phase, ising-ii/annulus/twist.md, lines 118–125, and os/vector/bridge.md,
lines 54–59. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open PhaseDiagram

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]

/-- The phase can be extended arbitrarily away from the pinned sites. -/
theorem pinned_shift (S : Finset I) (q : E → XY.Charge I) (A : E → ℝ) (v : I → Circle) :
    pinned S (XY.angleWeight q A 1) v =
      XY.partition (fun e => cut S (q e)) A (fun e => q e v) := by
  have hv : fixAngles S v v = v := by funext i; simp [fixAngles]
  have he (e : E) : q e v = cut S (q e) v * phases S q v e := by
    simpa only [hv, phases] using charge_fixAngles S (q e) v v
  rw [pinned_eq_partition, funext he]
  exact (partition_shift (fun e => cut S (q e)) A (phases S q v) v).symm

theorem pinned_gradient (S : Finset I) (q : E → XY.Charge I) {A : E → ℝ}
    (hA : ∀ e, 0 ≤ A e) (v : I → Circle) (t : E → ℝ) (he : ∀ e, q e v = Circle.exp (t e)) :
    pinned S (XY.angleWeight q A 1) 1 ≤ Real.exp ((∑ e, A e * (t e)^2) / 2) *
      pinned S (XY.angleWeight q A 1) v := by
  rw [pinned_eq_partition, phases_one, pinned_shift, funext he]
  exact partition_gradient _ hA t

theorem pinned_mul_const (S : Finset I) (q : E → XY.Charge I) (A : E → ℝ)
    (v : I → Circle) (a : Circle) (ha : ∀ e, q e (fun _ => a) = 1) :
    pinned S (XY.angleWeight q A 1) ((fun _ => a) * v) = pinned S (XY.angleWeight q A 1) v := by
  simp only [pinned_shift, map_mul, ha, one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
