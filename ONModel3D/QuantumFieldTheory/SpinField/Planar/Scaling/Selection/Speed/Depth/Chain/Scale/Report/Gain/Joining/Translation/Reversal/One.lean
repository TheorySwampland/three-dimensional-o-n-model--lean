module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Maximum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Kernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One connected occupied set pays for every subset column exactly once. -/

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



def packetFee (L D₀ s : ℝ) := 8 * exp 1 * maximumFee L D₀ / s

theorem Singles.one (h : Singles H L D₀ j X z) (hc : Cheap H L D₀ a s)
    (hH : 0 ≤ H) (hs : 0 < s) (hs' : s ≤ 1) (ht : ‖t‖ ≤ s)
    (hx : X.Nonempty) :
    row t (gas H z) (Reversal.raw H L D₀ j) X ≤
      (1/4)^j * packetFee L D₀ s ^ X.card := by
  refine (sum_le_sum (s := X.powerset) fun Y _ => h.column_le hc hH hs hs' ht hx Y).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,
    mul_left_comm,← mul_pow,show 2*columnFee L D₀ s = packetFee L D₀ s by
      unfold columnFee packetFee; ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
