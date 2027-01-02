module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Tensor

/-! Pull a weighted pointwise estimate of the exterior discrepancy through the actual simultaneous tensor of frozen letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (stack empty price_stack)
open Letter.Period.Magnetic.Recovery.Full (empty_join)
open Acceleration.Support (Carrier Fiber Space tensor tensor_bound unit)
open Translation.Reversal.Monomial (Frozen frozen frozenPrice frozenPrice_pos
  frozen_carrier frozenLift frozenLift_apply)
open scoped Classical

variable {κ : Type} {G : Frame κ} {β χ : Wide} {u v r K L : ℝ}
    {X V : Finset Site} (z : Frozen G v r V)

local notation "v₀" => Translation.Reversal.Monomial.join empty z

set_option maxHeartbeats 950000

theorem frozen_bound (hr : 0 < r) (hv : v ≤ r/2) (hu : r/2 ≤ u)
    (hV : V ⊆ X) (hχ : β.val ≤ χ.val)
    {T : Table.Map (Fiber G u r X)} (hK : 0 ≤ K)
    (hT : ∀ w : Fiber G (r/2) r V, ∀ hw : Carrier G u r X w.val,
      |Slot.price G β.val w.val * T ⟨w.val,hw⟩| ≤ K * Slot.price G χ.val w.val) :
    ‖frozenLift V v hχ (unit G u r X) T‖ ≤ K * Real.exp χ.val := by
  refine (Table.norm_le (mul_nonneg hK (Real.exp_pos _).le)).mpr fun z => ?_
  have hw := frozen_half z hr hv
  have hd := hw.enlarge hu hV
  rw [Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ (frozenPrice_pos χ z)
  rw [← abs_of_pos (frozenPrice_pos χ z),← abs_mul,
    frozenLift_apply hχ (unit G u r X) T z hd,abs_of_pos (frozenPrice_pos χ z),mul_comm _ (K * _),mul_assoc K]
  exact (hT ⟨_,hw⟩ hd).trans (mul_le_mul_of_nonneg_left (joined_price z χ) hK)

theorem frozen_reading (hr : 0 < r) (hv : v ≤ r/2) (hu : r/2 ≤ u)
    (hV : V ⊆ X) (hχ : β.val ≤ χ.val)
    {T : Table.Map (Fiber G u r X)} (hK : 0 ≤ K)
    (hT : ∀ w : Fiber G (r/2) r V, ∀ hw : Carrier G u r X w.val,
      |Slot.price G β.val w.val * T ⟨w.val,hw⟩| ≤ K * Slot.price G χ.val w.val)
    {y : ∀ i : ↥V, Space G v r {i.val}} (hy : ∀ i, ‖y i‖ ≤ L) :
    ‖N.eval _ (frozen y) (frozenLift V v hχ (unit G u r X) T)‖ ≤ L ^ V.card * (K * Real.exp χ.val) := by
  refine (N.norm_pair _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (frozen_bound hr hv hu hV hχ hK hT)
    (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right (frozen_norm hy) (mul_nonneg hK (Real.exp_pos _).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
