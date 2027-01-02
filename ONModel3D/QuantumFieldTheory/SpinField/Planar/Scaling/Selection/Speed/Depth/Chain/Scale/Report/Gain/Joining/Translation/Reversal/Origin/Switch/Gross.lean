module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Carry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Parent
import Mathlib.Tactic.Positivity

/-! Pay an arbitrary stopped alphabet by its cardinality. The first selected packet also contributes the reserved power of the support size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop

open Finset
open Precision.Partition (Objects)
open Turn
open Turn.Draw (Marked)
open scoped Classical

variable {m M j N : ℕ} {H q q' K K' ρ B x y : ℝ}
    {X V : Finset Site} {P : Objects}
    {u v : ℕ → Finset Site → ℝ}

open Translation.Packet (packets)
open Acceleration.Register (support)
open Turn.Draw (output)

variable {L : Experiment.Layout m} {A : Finset L.Index}
    {E : ℕ → Objects} {G : ℕ → Finset Site → ℝ → ℝ → Prop}

open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (capacity)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision (schedule)
open Real (exp log)
variable {w : ℕ} {z : ℝ}
    (hH : 0 ≤ H) (hw : capacity H ≤ w) (hB : 0 ≤ B)
    (hs : ∀ j < N, ∀ Y ∈ E j, Precision.Count.Connected H Y)
    (hq : 0 < q') (ha : Precision.Count.constant H * exp (2-log (q'^2)) ≤ 1/2)
    (hK : 0 ≤ K') (hb : 2 ≤ (width m:ℝ)) (hM : 0 < M)
    (hf : 2*w*(Translation.Packet.allowance m H*K') ≤ 1)

include hH hw hB hs hq ha hK hb hM hf

theorem Carried.gross_card (h : Carried A H E (envelope m M q' K') N B G)
    (h₀ : G 0 ∅ x z) : |x| ≤ B * exp A.card := by
  have hA : 0 ≤ Translation.Packet.allowance m H :=
    mul_nonneg (Nat.cast_nonneg _) (Precision.Count.fee_pos H 2).le
  have hl := h.transfers.first hH hw hB hs hq ha hK hb hM (traced_initial h₀)
  have hC := mul_nonneg hA hK
  have hd := budget (w:=w) (r:=1) (y:=1) zero_le_one hC zero_le_one
    (by rw [mul_one]; exact hf) N
  rw [one_mul] at hd
  have hx := hl.stopped (fun j => by unfold schedule; positivity)
    zero_le_one hd (parent_price A N)
  exact (((hx.expansion le_rfl).1).bound hB).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hd)) hB)


theorem Carried.switch_bound (h : Carried A H E u N B G)
    (d : Discount ρ u (envelope m M q' K')) (hN : 0 < N)
    (D : Objects) (f g : Marked → ℝ)
    (hx : x = ∑ p ∈ Draw.attached m H (E 0) (Finset.image (index 0 m) ((∅ : Finset Site) ∪ sites A 0)), Turn.Draw.price p.1 *
      ((∏ Y ∈ p.1, u 0 Y) * if p.1 ∈ packets H D then
        if X ⊆ Acceleration.Register.support p.1 then f p else 0 else 0))
    (hn : ∀ p ∈ Draw.attached m H (E 0) (Finset.image (index 0 m) ((∅ : Finset Site) ∪ sites A 0)), p.1 ∈ packets H D →
      G 1 ((Finset.image (index 0 m) ((∅ : Finset Site) ∪ sites A 0)) ∪ Draw.output m p.2) (f p) (g p)) :
    |x| ≤ B * exp A.card * ρ^X.card := by
  obtain ⟨z,h₀⟩ := h.first_switch d hN D f g hx hn
  have h₁ : starting G (x/ρ^X.card) z 0 ∅ (x/ρ^X.card) z :=
    .inl ⟨rfl,rfl,rfl,rfl⟩
  have h₂ := h₀.gross_card hH hw hB hs hq ha hK hb hM hf h₁
  rw [abs_div,abs_of_pos (pow_pos d.pos _),div_le_iff₀ (pow_pos d.pos _)] at h₂
  exact h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
