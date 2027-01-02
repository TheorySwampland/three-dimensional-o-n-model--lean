module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Drop
import Mathlib.Tactic.Ring

/-! At the stationary point use the zero width of the same high table. This keeps the full gain of every enclosing mark while compensating all input endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Network Network.Flow
open Acceleration.Start (cost_nonneg)
open Acceleration.Start.Transfer (amount)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {o : F.Tables} {Z : Flow.Family → ℝ}
    (t : Grade.Gain F o)

set_option maxHeartbeats 900000

theorem stationary (hs : Steady F.cost F.period_pos o Z)
    (hr : G.ratio.val = F.ratio.val) (hc : t.a * F.cost ≤ G.cost)
    (w : Flow.Family) :
    Acceleration.Start.Transfer.amount t.a w * |Z w| ≤ max 1 ‖t.sheet‖ * Slot.price G 0 w := by
  let a : Wide := ⟨0,le_rfl,zero_le_one⟩
  have ht := zero_lt_one.trans_le t.one
  have he := Grade.value_le F t.sheet a w
  rw [t.steady hs a,Grade.boost,abs_mul,abs_of_pos (pow_pos ht _),load,
    show a.val = 0 from rfl,zero_mul,Real.exp_zero,mul_one] at he
  rw [Acceleration.Start.Transfer.amount,Slot.price,hr,zero_mul,Real.exp_zero,mul_one]
  have hm := markPrice_pos F.ratio.property
  have hK : 0 ≤ max 1 ‖t.sheet‖ := zero_le_one.trans (le_max_left ..)
  calc
    _ ≤ t.a^(Grade.total w+w.1) * |Z w| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ t.one (Grade.count_le w)) (abs_nonneg _)
    _ = t.a^w.1 * (t.a^Grade.total w * |Z w|) := by rw [pow_add]; ring
    _ ≤ t.a^w.1 * (max 1 ‖t.sheet‖ * (F.cost^w.1 * markPrice F.ratio.val^count w.2)) :=
      mul_le_mul_of_nonneg_left he (pow_pos ht _).le
    _ = max 1 ‖t.sheet‖ * ((t.a*F.cost)^w.1 * markPrice F.ratio.val^count w.2) := by
      rw [mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_pos ht F.cost_pos).le hc _) (pow_pos hm _).le) hK

theorem zero_join (G : Frame κ) (w v : Flow.Family) :
    Slot.price G 0 (Flow.join w v) = Slot.price G 0 w * Slot.price G 0 v := by
  simp only [Slot.price,zero_mul,Real.exp_zero,mul_one,count_join]
  change G.cost^(w.1+v.1) * _ = _
  rw [pow_add,pow_add]
  ring

theorem zero_price_le (G : Frame κ) (a : Wide) (w : Flow.Family) :
    Slot.price G 0 w ≤ Slot.price G a.val w := by
  rw [Slot.price,Slot.price,zero_mul,Real.exp_zero,mul_one]
  exact le_mul_of_one_le_right
    (mul_pos (pow_pos G.cost_pos _) (pow_pos (markPrice_pos G.ratio.property) _)).le
    (Real.one_le_exp (mul_nonneg a.nonneg (cost_nonneg _ _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
