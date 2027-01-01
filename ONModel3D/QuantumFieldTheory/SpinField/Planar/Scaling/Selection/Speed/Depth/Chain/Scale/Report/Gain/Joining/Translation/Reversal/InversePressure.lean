module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.LocalPrice
import Mathlib.Tactic.Positivity

/-! Invert only the true scalar gas. The cost of the inverse grows at most exponentially in the local number of sites. -/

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



theorem Singles.inverse_pressure (h : Singles H L D₀ j X z) (hc : Cheap H L D₀ a s)
    (hH : 0 ≤ H) (ht : ‖t‖ ≤ s) :
    ‖(pressure t (gas H z) X)⁻¹‖ ≤ exp 1 ^ X.card := by
  have hl := (hc.local_gas hH ht h).reserve.small
  rw [gas,scalar_partition hH,norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hl.nonzero),
    ← Real.exp_natCast_mul,mul_one]
  exact hl.lower.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (h.reserve hc hH ht)) (norm_nonneg _))

theorem Singles.regular (h : Singles H L D₀ j X z) (hc : Cheap H L D₀ a s)
    (hH : 0 ≤ H) (ht : ‖t‖ ≤ s) :
    Regular t (gas H z) X :=
  pressure_regular hH (hc.local_gas hH ht h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
