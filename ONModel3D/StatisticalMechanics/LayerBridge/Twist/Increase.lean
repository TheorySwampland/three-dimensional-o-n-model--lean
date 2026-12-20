module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Gap
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CouplingOrder

/-! Aligned comparison for increasing couplings, ising-ii/annulus/twist.md,
lines 40–82, and os/vector/bridge.md, line 54. Along the segment from
the stronger to the weaker couplings, the derivative of the log ratio
is a nonnegative linear combination of the angle gaps. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open PhaseDiagram.XY
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison (compare_endpoints)

variable {I E : Type} [Fintype I] [Fintype E] {A B : E → ℝ}

theorem partition_ratio (q : E → Charge I) (hB : ∀ e, 0 ≤ B e) (hA : ∀ e, B e ≤ A e)
    (v : E → Circle) :
    partition q A v * partition q B 1 ≤ partition q A 1 * partition q B v := by
  have hd (e) : 0 ≤ (A-B) e := sub_nonneg.mpr (hA e)
  have hu (e) : (A-B) e ≤ A e := sub_le_self _ (hB e)
  have he := compare_endpoints (logDifference_deriv q A (A-B) v) (by
    intro t ht
    exact Finset.sum_nonneg fun e _ =>
      mul_nonneg (hd e) (gap_nonneg q (fun i => (decrease_mem hd hu ht i).1) v e))
  have h1 : decrease A (A-B) 1 = B := by ext e; simp [decrease]
  have hp := PhaseDiagram.XY.partition_pos q
  simp only [logDifference, decrease_zero, h1, ← Real.log_div (hp _ _).ne' (hp _ _).ne'] at he
  rw [Real.log_le_log_iff (div_pos (hp _ _) (hp _ _)) (div_pos (hp _ _) (hp _ _)),
    div_le_div_iff₀ (hp _ _) (hp _ _)] at he
  exact he.trans_eq (mul_comm _ _)

theorem partition_le (q : E → Charge I) (hA : ∀ e, 0 ≤ A e) (v : E → Circle) :
    partition q A v ≤ partition q A 1 := by
  have hz (z : E → Circle) : partition q 0 z = 1 := by simp [partition, angleWeight]
  simpa only [hz, mul_one] using partition_ratio (B := 0) q (fun _ => le_rfl) hA v

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
