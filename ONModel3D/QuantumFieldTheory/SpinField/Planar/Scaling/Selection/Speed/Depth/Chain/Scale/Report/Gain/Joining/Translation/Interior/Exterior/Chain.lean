module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Outside
import Mathlib.Tactic.Ring

/-! Enclosing rings and their outer templates contribute a fixed number of items and exactly one extra mark per level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Network Network.Flow
open Acceleration.Start.Transfer (amount amount_join)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {o : F.Tables} {Z : Flow.Family → ℝ}
    (t : Grade.Gain F o) (hr : G.ratio.val = F.ratio.val)
    (w : Flow.Family) (q : Flow.Sphere) (n : ℕ)

set_option maxHeartbeats 850000

theorem extra_price {d : ℕ} (G : Frame κ) (v : Flow.Family)
    (hd : v.1 ≤ d) (hn : count v.2 = n) :
    Slot.price G 0 v ≤ (max 1 G.cost)^d * markPrice G.ratio.val^n := by
  rw [Slot.price,zero_mul,Real.exp_zero,mul_one,hn]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ G.cost_pos.le (le_max_right ..) _).trans
      (pow_le_pow_right₀ (le_max_left ..) hd)) (pow_pos (markPrice_pos G.ratio.property) _).le

include hr in
theorem ring_price :
    Slot.price G 0 (Network.Flow.Frame.wrap ((w,q),n)) ≤
      Slot.price G 0 w * (max 1 G.cost * markPrice F.ratio.val^n) := by
  have h := extra_price n G (ring q n) (card_ring q n) (count_ring q n)
  rw [pow_one,hr] at h
  rw [Network.Flow.Frame.wrap,zero_join]
  exact mul_le_mul_of_nonneg_left h (Slot.price_pos ..).le

include hr in
theorem crown_price (k : Fin F.ends.count) :
    Slot.price G 0 (Flow.join w (F.crown k ((w,q),n))) ≤
      Slot.price G 0 w *
        ((max 1 G.cost)^(1+(F.ends.outer k).size) * markPrice F.ratio.val^n) := by
  have h₁ : (F.crown k ((w,q),n)).1 ≤ 1+(F.ends.outer k).size :=
    Nat.add_le_add_right (card_ring _ n) _
  have h₂ : count (F.crown k ((w,q),n)).2 = n := by
    rw [Network.Flow.Frame.crown,reachOut,count_join,count_ring,Pattern.count_at,add_zero]
  have h := extra_price n G _ h₁ h₂
  rw [hr] at h
  rw [zero_join]
  exact mul_le_mul_of_nonneg_left h (Slot.price_pos ..).le

theorem amount_le_join {c : ℝ} (hc : 1 ≤ c) (w v : Flow.Family) :
    Acceleration.Start.Transfer.amount c w ≤ Acceleration.Start.Transfer.amount c (Flow.join w v) := by
  rw [amount_join]
  exact le_mul_of_one_le_right (pow_pos (zero_lt_one.trans_le hc) _).le (one_le_pow₀ hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
