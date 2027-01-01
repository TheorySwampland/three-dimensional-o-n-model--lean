module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Centered
import Mathlib.Tactic.Positivity

/-! An occupied support carries the layer decay at least once, regardless of its number of components. -/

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

def raw (H L D₀ : ℝ) (j : ℕ) (X : Finset Site) :=
  ∏ Y ∈ split H X, ‖feeAt L D₀ j Y‖

def maximumFee (L D₀ : ℝ) := max 1 (max L D₀)

variable {Y₀ : Finset Site}

theorem raw_nonneg : 0 ≤ raw H L D₀ j X := prod_nonneg fun _ _ => norm_nonneg _

theorem raw_empty (hH : 0 ≤ H) : raw H L D₀ j ∅ = 1 := by
  rw [raw,split_empty hH,prod_empty]

theorem maximumFee_ge (L D₀ : ℝ) : 1 ≤ maximumFee L D₀ := le_max_left ..

theorem fee_le (hc : Cheap H L D₀ a s) (hx : X.Nonempty) :
    ‖feeAt L D₀ j X‖ ≤ (1/4)^j * maximumFee L D₀ ^ X.card := by
  have hl := hc.unit
  have hd := hc.extra
  have hm := zero_le_one.trans (maximumFee_ge L D₀)
  have he : L ≤ maximumFee L D₀ := le_trans (le_max_left ..) (le_max_right ..)
  have he' : D₀ ≤ maximumFee L D₀ := le_trans (le_max_right ..) (le_max_right ..)
  have hh : maximumFee L D₀ ^ X.card = maximumFee L D₀ * maximumFee L D₀ ^ (X.card-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (card_pos.mpr hx)]
  rw [feeAt,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),mul_comm L,mul_assoc,hh]
  exact mul_le_mul_of_nonneg_left (mul_le_mul he (pow_le_pow_left₀ hd.le he' _)
    (by positivity) hm) (by positivity)

theorem raw_le (hc : Cheap H L D₀ a s) (hH : 0 ≤ H) (hx : X.Nonempty) :
    raw H L D₀ j X ≤ (1/4)^j * maximumFee L D₀ ^ X.card := by
  have hp := split_packet hH X
  have hh : (split H X).Nonempty := by
    obtain ⟨x,hx⟩ := hx
    obtain ⟨Y,hy,_⟩ := mem_support.mp ((support_split H X).symm.subset hx)
    exact ⟨Y,hy⟩
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun Y hy => fee_le (j := j) hc (hp.connected Y hy).1)).trans ?_
  have hm := zero_le_one.trans (maximumFee_ge L D₀)
  rw [prod_mul_distrib,prod_const,prod_pow_eq_pow_sum,
    show ∑ Y ∈ split H X, Y.card = X.card by change size _ = _; rw [← hp.support_card,support_split]]
  exact mul_le_mul_of_nonneg_right
    (pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      (card_pos.mpr hh).ne') (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
