module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Increase
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Pin

/-! Pinning a subset of angles separates each character into a free
character and a fixed phase. This gives the aligned ratio comparison
in ising-ii/annulus/twist.md, lines 40–82, and os/vector/bridge.md,
lines 54–59. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open MeasureTheory PhaseDiagram

variable {I E : Type} [DecidableEq I]

def cut (S : Finset I) (q : XY.Charge I) : XY.Charge I :=
  q.comp
    { toFun := fixAngles S 1
      map_one' := by funext i; simp [fixAngles]
      map_mul' := by
        intro x y
        funext i
        by_cases hi : i ∈ S <;> simp [fixAngles, hi]
      continuous_toFun := (continuous_fixAngles S).comp (continuous_const.prodMk continuous_id) }

theorem cut_apply (S : Finset I) (q : XY.Charge I) (z : I → Circle) :
    cut S q z = q (fixAngles S 1 z) := rfl

def phases (S : Finset I) (q : E → XY.Charge I) (a : I → Circle) (e : E) : Circle :=
  q e (fixAngles S a 1)

theorem phases_one (S : Finset I) (q : E → XY.Charge I) : phases S q 1 = 1 := by
  funext e
  rw [phases, show fixAngles S (1 : I → Circle) 1 = 1 by funext i; simp [fixAngles], map_one]
  rfl

theorem charge_fixAngles (S : Finset I) (q : XY.Charge I) (a z : I → Circle) :
    q (fixAngles S a z) = cut S q z * q (fixAngles S a 1) := by
  rw [cut_apply, ← map_mul]
  apply congrArg q
  funext i
  by_cases hi : i ∈ S <;> simp [fixAngles, hi]

variable [Fintype I] [Fintype E] {A B : E → ℝ}

theorem pinned_eq_partition (S : Finset I) (q : E → XY.Charge I) (A : E → ℝ)
    (a : I → Circle) :
    pinned S (XY.angleWeight q A 1) a =
      XY.partition (fun e => cut S (q e)) A (phases S q a) := by
  unfold pinned XY.partition
  apply integral_congr_ae
  filter_upwards with z
  simp only [XY.angleWeight, Pi.one_apply, mul_one, charge_fixAngles S _ a z, phases]

theorem pinned_ratio (S : Finset I) (q : E → XY.Charge I)
    (hB : ∀ e, 0 ≤ B e) (hA : ∀ e, B e ≤ A e) (a : I → Circle) :
    pinned S (XY.angleWeight q A 1) a * pinned S (XY.angleWeight q B 1) 1 ≤
      pinned S (XY.angleWeight q A 1) 1 * pinned S (XY.angleWeight q B 1) a := by
  simp only [pinned_eq_partition, phases_one]
  exact partition_ratio _ hB hA _

theorem pinned_le (S : Finset I) (q : E → XY.Charge I) (hA : ∀ e, 0 ≤ A e)
    (a : I → Circle) :
    pinned S (XY.angleWeight q A 1) a ≤ pinned S (XY.angleWeight q A 1) 1 := by
  simp only [pinned_eq_partition, phases_one]
  exact partition_le _ hA _

theorem integral_pinned_ratio (S : Finset I) (q : E → XY.Charge I)
    (hB : ∀ e, 0 ≤ B e) (hA : ∀ e, B e ≤ A e) :
    XY.partition q A 1 * pinned S (XY.angleWeight q B 1) 1 ≤
      pinned S (XY.angleWeight q A 1) 1 * XY.partition q B 1 := by
  have hi (C : E → ℝ) : Integrable (pinned S (XY.angleWeight q C 1)) (XY.product I) :=
    (continuous_pinned S (XY.continuous_angleWeight q C 1)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h := integral_mono ((hi A).mul_const (pinned S (XY.angleWeight q B 1) 1))
    ((hi B).const_mul (pinned S (XY.angleWeight q A 1) 1)) (pinned_ratio S q hB hA)
  rw [integral_mul_const, integral_const_mul,
    integral_pinned_one S (XY.continuous_angleWeight q A 1),
    integral_pinned_one S (XY.continuous_angleWeight q B 1)] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
end
