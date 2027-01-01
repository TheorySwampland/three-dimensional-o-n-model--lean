module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Boundary
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At the boundary the parameter power can be divided out exactly, with no loss depending on the stage. -/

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



def columnFee (L D₀ s : ℝ) := 4 * exp 1 * maximumFee L D₀ / s

theorem Singles.shell (h : Singles H L D₀ j X z) (hc : Cheap H L D₀ a s)
    (hH : 0 ≤ H) (hs : 0 < s) (hs' : s ≤ 1) (ht : ‖t‖ = s)
    (hx : X.Nonempty) (Y : Finset Site) :
    ‖column t (gas H z) X Y‖ * Reversal.raw H L D₀ j Y ≤
      (1/4)^j * columnFee L D₀ s ^ X.card := by
  rw [columnFee,div_pow _ s,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm _ (s^X.card),
    ← mul_assoc,← ht,← norm_pow,← norm_mul,centered_eq (h.regular hc hH ht.le) hx,difference]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) raw_nonneg).trans ?_
  rw [sum_mul]
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  have hh (W) (hw : W ∈ X.powerset) := h.fraction hc hH hs' ht.le (mem_powerset.mp hw) Y
  simp only [norm_mul] at hh
  refine (sum_le_sum hh).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,
    mul_left_comm,← mul_pow,show (2:ℝ)*(2*exp 1*maximumFee L D₀) =
      4*exp 1*maximumFee L D₀ by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
