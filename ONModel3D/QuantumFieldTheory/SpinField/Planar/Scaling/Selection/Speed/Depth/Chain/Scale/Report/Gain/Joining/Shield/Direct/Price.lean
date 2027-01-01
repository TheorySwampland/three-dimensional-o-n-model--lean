module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Direct.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Chain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The reciprocal price of each frozen packet cancels exactly against the product of the corresponding slot prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open scoped Classical
open Fair (SlotIndex append Valid degree payment)
open Acceleration.Register (Geometry size support)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (Reading packets mem_packets labels outside restore)
open Translation.Reversal (feeAt)
open Translation.Reversal.Average (branches)
open Turn.Draw (Marked output Choice assemble)

variable {m j N : ℕ} {r u δ H C K : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M₀ M : Finset Site}
    {T : Finset (Finset Site)} {v : Marked} {b b₀ : Reading}
    {J : Finset SlotIndex → ℂ} {L : Finset SlotIndex}

open Translation.Packet (scale)
open Translation.Reversal (lastCost)
variable {B y : ℝ} {α : ℂ}

theorem charge (hl : Valid H U j L) (hB : 0 ≤ B)
    (h : ‖α‖ * (y * payment C K L) ≤ B/4) (T : Finset (Finset Site)) :
    ‖α * (scale (feeAt C K (j+1)) T)⁻¹‖ * (y * payment C K (append L j T)) ≤ B/4 := by
  rw [hl.payment_eq,norm_mul,norm_inv,scale,norm_prod]
  generalize ∏ X ∈ T, ‖feeAt C K (j+1) X‖ = z
  by_cases hz : z = 0
  · rw [hz,inv_zero,mul_zero,zero_mul]
    positivity
  calc
    _ = ‖α‖ * (y * payment C K L) * (z⁻¹ * z) := by ring
    _ ≤ _ := by rw [inv_mul_cancel₀ hz,mul_one]; exact h

theorem terminal (h : Fair.Matches H U t J N M L b) (hl : Valid H U N L)
    (ht : T ∈ packets H (outside H (U (N+1)) M)) (h₀ : t ≠ 0)
    (hf : ‖J (append L N T)‖ ≤
      y * (‖t‖^degree (append L N T) * payment C K (append L N T)))
    (hα : ‖α‖ * (y * payment C K L) ≤ B/4) :
    ‖α * restore t b T‖ ≤ B/4 * ∏ X ∈ T, lastCost C K N t X := by
  rw [h.read hl ht,norm_mul,norm_pow,mul_left_comm y] at hf
  have hp := le_of_mul_le_mul_left hf (pow_pos (norm_pos_iff.mpr h₀) _)
  rw [hl.payment_eq,← mul_assoc] at hp
  exact finish hp hα

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
