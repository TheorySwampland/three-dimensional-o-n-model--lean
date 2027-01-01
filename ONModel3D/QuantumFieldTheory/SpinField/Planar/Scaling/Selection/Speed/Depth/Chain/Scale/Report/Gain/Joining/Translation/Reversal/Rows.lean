module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Disjoint

/-! The row estimate is unchanged by the number, position or signs of frozen exterior observations. -/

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

theorem row_empty (hH : 0 ≤ H) :
    row t (gas H z) (raw H L D₀ j) ∅ = 1 := by
  have he : gas H z ∅ = 1 := scalar_empty hH z
  simp [row,column,zero_value he,raw_empty hH,basis]

theorem Singles.row_le (h : Singles H L D₀ j (support V) z) (hc : Cheap H L D₀ a s)
    (hH : 0 ≤ H) (hs : 0 < s) (hs' : s ≤ 1) (ht : ‖t‖ ≤ s)
    (hv : Acceleration.Register.Packet H V)
    (hL : packetFee L D₀ s ≤ L') (hD : packetFee L D₀ s ≤ D') :
    row t (gas H z) (Reversal.raw H L D₀ j) (support V) ≤ ∏ X ∈ V, ‖feeAt L' D' j X‖ := by
  induction V using Finset.induction_on with
  | empty => simp [support,row_empty hH]
  | @insert Y V hy ih =>
    have hm := mem_insert_self Y V
    have hd : (lattice H).Apart Y (support V) := by
      apply (apart_iff hH).mpr
      intro i hi b hb
      obtain ⟨Z,hz,hb⟩ := mem_support.mp hb
      exact hv.apart Y hm Z (mem_insert_of_mem hz) (ne_of_mem_of_not_mem hz hy).symm i hi b hb
    have he : support (insert Y V) = Y ∪ support V := by simp [support]
    rw [he] at h
    rw [he,row_union hH hd (h.regular hc hH ht),prod_insert hy]
    exact mul_le_mul ((h.mono subset_union_left).connected hc hH hs hs' ht
      (hv.connected Y hm).1 hL hD) (ih (h.mono subset_union_right) (hv.mono (subset_insert ..)))
      (row_nonneg fun _ => raw_nonneg) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
