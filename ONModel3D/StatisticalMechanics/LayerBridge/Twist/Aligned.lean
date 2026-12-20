module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Slice
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Maximum

/-! Conditioning on the interface leaves a character system with fixed
phases. The aligned interface and aligned observations attain the maximum,
ising-ii/annulus/twist.md, lines 84–96, and os/vector/bridge.md, lines 54–59. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open PhaseDiagram

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
  {S T : Finset I} {J : E → ℝ}

theorem given_eq_angle (hd : Disjoint S T) (q : E → XY.Charge I) (J : E → ℝ)
    (a b : I → Circle) :
    given S T (XY.angleWeight q J 1) a b =
      pinned S (XY.angleWeight (fun e => cut T (q e)) J (phases T q b)) a /
        XY.partition (fun e => cut T (q e)) J (phases T q b) := by
  have he : (fun z => XY.angleWeight q J 1 (fixAngles T b z)) =
      XY.angleWeight (fun e => cut T (q e)) J (phases T q b) := by
    funext z
    simp only [XY.angleWeight, Pi.one_apply, mul_one, charge_fixAngles T _ b z, phases]
  rw [given, joint, ← pinned_twice hd (XY.continuous_angleWeight q J 1) a b, he,
    pinned_eq_partition]

theorem given_max (hd : Disjoint S T) (q : E → XY.Charge I) (hJ : ∀ e, 0 ≤ J e)
    (a b : I → Circle) :
    given S T (XY.angleWeight q J 1) a b ≤ given S T (XY.angleWeight q J 1) 1 1 := by
  rw [given_eq_angle hd, given_eq_angle hd, phases_one,
    div_le_div_iff₀ (XY.partition_pos _ _ _) (XY.partition_pos _ _ _)]
  exact pinned_max S (fun e => cut T (q e)) hJ (phases T q b) a

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
