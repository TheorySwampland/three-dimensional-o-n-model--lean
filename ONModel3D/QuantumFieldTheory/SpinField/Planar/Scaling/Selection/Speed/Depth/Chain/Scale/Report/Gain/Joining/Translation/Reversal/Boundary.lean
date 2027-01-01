module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.InversePressure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed radius controls the weighted scalar column on every subregion of the same physical packet. -/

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



theorem Singles.numerator (h : Singles H L D₀ j X z) (hc : Cheap H L D₀ a s)
    (hH : 0 ≤ H) (ht : ‖t‖ ≤ 1) (hw : W ⊆ X) (Y : Finset Site) :
    ‖evaluate t (centeredColumn (gas H z) Y) W‖ * Reversal.raw H L D₀ j Y ≤
      (1/4)^j * (2 * maximumFee L D₀) ^ X.card := by
  have hh := raw_nonneg (H := H) (L := L) (D₀ := D₀) (j := j) (X := Y)
  have hu := zero_le_one.trans (maximumFee_ge L D₀)
  unfold evaluate
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) hh).trans ?_
  rw [sum_mul]
  have hp (Z) (hz : Z ∈ W.powerset) :
      ‖t^Z.card • centeredColumn (gas H z) Y Z‖ * Reversal.raw H L D₀ j Y ≤
        (1/4)^j * maximumFee L D₀ ^ X.card := by
    rw [norm_smul,norm_pow,mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) hh)
      (pow_le_one₀ (norm_nonneg _) ht)).trans
        (h.flat hc hH ((mem_powerset.mp hz).trans hw) Y)
  refine (sum_le_sum hp).trans ?_
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,mul_pow (2:ℝ)]
  rw [mul_left_comm ((1/4:ℝ)^j) ((2:ℝ)^X.card)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_card hw))
    (by positivity)

theorem Singles.fraction (h : Singles H L D₀ j X z) (hc : Cheap H L D₀ a s)
    (hH : 0 ≤ H) (hs : s ≤ 1) (ht : ‖t‖ ≤ s) (hw : W ⊆ X) (Y : Finset Site) :
    ‖(pressure t (gas H z) W)⁻¹ * evaluate t (centeredColumn (gas H z) Y) W‖ *
      Reversal.raw H L D₀ j Y ≤ (1/4)^j * (2 * exp 1 * maximumFee L D₀) ^ X.card := by
  rw [norm_mul,mul_assoc]
  have he := ((h.mono hw).inverse_pressure hc hH ht).trans
    (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr (by norm_num)) (card_le_card hw))
  refine (mul_le_mul he (h.numerator hc hH (ht.trans hs) hw Y)
    (mul_nonneg (norm_nonneg _) raw_nonneg) (by positivity)).trans_eq ?_
  simp only [mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
