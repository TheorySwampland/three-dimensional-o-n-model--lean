module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.One
import Mathlib.Tactic.Positivity

/-! One larger geometric price absorbs the volume cost and retains the original decay in the number of layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Translation.Packet (allowance capacity weight)
open Precision.Count (constant fee fee_pos degree neighbors)
variable {L D₀ a K C κ ρ : ℝ}

variable {g : Finset Site → ℂ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a₀ : Finset Site → ℂ} {f : Finset Site → E} {Y Z : Finset Site}

open Reference.Gas (difference)
variable {X₀ : Finset Site}



variable {L' D' : ℝ}

theorem packetFee_pos (L D₀ : ℝ) (hs : 0 < s) : 0 < packetFee L D₀ s := by
  have hh := zero_lt_one.trans_le (maximumFee_ge L D₀)
  unfold packetFee
  positivity

theorem Singles.connected (h : Singles H L D₀ j X z) (hc : Cheap H L D₀ a s)
    (hH : 0 ≤ H) (hs : 0 < s) (hs' : s ≤ 1) (ht : ‖t‖ ≤ s)
    (hx : X.Nonempty) (hL : packetFee L D₀ s ≤ L') (hD : packetFee L D₀ s ≤ D') :
    row t (gas H z) (Reversal.raw H L D₀ j) X ≤ ‖feeAt L' D' j X‖ := by
  have hu := packetFee_pos L D₀ hs
  have hl := hu.trans_le hL
  have hd := hu.trans_le hD
  refine (h.one hc hH hs hs' ht hx).trans ?_
  have hp : packetFee L D₀ s ^ X.card = packetFee L D₀ s * packetFee L D₀ s ^ (X.card-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (card_pos.mpr hx)]
  rw [feeAt,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),mul_comm L',mul_assoc,hp]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hL (pow_le_pow_left₀ hu.le hD _)
    (by positivity) hl.le) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
