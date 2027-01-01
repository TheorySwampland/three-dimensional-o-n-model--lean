module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Matching
import Mathlib.Tactic.NormNum

/-! A bound for the product of a finite set of activities, with an explicit index for the chart used at each scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair

open Finset
open scoped Classical

open Translation.Reversal (feeAt)

variable {C K : ℝ} {t : ℂ} {L : Finset SlotIndex}

def volume (L : Finset SlotIndex) := ∑ i ∈ L, (i.1 + i.2.card)

theorem cost {G : Fin L.card → Type} [∀ i, NormedAddCommGroup (G i)]
    (e : Fin L.card ≃ ↥L) (p : ∀ i, G i)
    (hp : ∀ i, (2:ℝ)^((e i).val.1+(e i).val.2.card) * ‖p i‖ ≤
      ‖Translation.Packet.weight (feeAt C K (e i).val.1) t (e i).val.2‖) :
    (2:ℝ)^volume L * (∏ i, ‖p i‖) ≤ ‖t‖^degree L * payment C K L := by
  have hs : volume L = ∑ i, ((e i).val.1 + (e i).val.2.card) := by
    rw [e.sum_comp (fun i => i.val.1 + i.val.2.card)]
    exact (sum_attach L (fun i => i.1 + i.2.card)).symm
  rw [hs,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  refine (prod_le_prod₀ (fun i _ => mul_nonneg (pow_nonneg (by norm_num) _) (norm_nonneg _))
    fun i _ => hp i).trans_eq ?_
  rw [e.prod_comp (fun X =>
    ‖Translation.Packet.weight (feeAt C K X.val.1) t X.val.2‖)]
  have he := prod_attach L (fun i => ‖Translation.Packet.weight (feeAt C K i.1) t i.2‖)
  refine he.trans ?_
  simp only [Translation.Packet.weight,norm_mul,norm_pow,prod_mul_distrib,
    prod_pow_eq_pow_sum,payment,degree]
  exact mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
