module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Expense
import Mathlib.Tactic.Positivity

/-! A one-component reading controls every scalar partition, also on proper subregions. -/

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

theorem Cheap.weighted (h : Cheap H L D₀ a s) (hH : 0 ≤ H) (ht : ‖t‖ ≤ s)
    {f : Finset Site → ℝ} (hf : ∀ Y ∈ pieces (lattice H) X,
      f Y ≤ ‖Packet.weight (feeAt L D₀ j) t Y‖) (x : Site) :
    ∑ Y ∈ pieces (lattice H) X with x ∈ Y, f Y * exp (3*Y.card) ≤
      fee H 3 * (L*(1/4)^j*‖t‖) := by
  have hL := h.unit
  refine Precision.Count.weighted (fun _ => Packet.piece_connected hH)
    (by positivity) h.count (fun Y hy => ?_) x
  exact (mul_le_mul_of_nonneg_right (hf Y hy) (Real.exp_pos _).le).trans
    (Packet.priced_weight ht (Packet.piece_connected hH hy).1
      (h.support ((norm_nonneg _).trans ht) le_rfl j Y))

theorem Cheap.local_gas (h : Cheap H L D₀ a s) (hH : 0 ≤ H) (ht : ‖t‖ ≤ s)
    (hz : ∀ Y ∈ pieces (lattice H) X, ‖z {Y}‖ ≤ ‖feeAt L D₀ j Y‖) :
    Vacuum.Local (blocks (lattice H)) (pieces (lattice H) X) id (neighbors H) card
      (fee H 3*(L*s)) (charge t z) := by
  have hs := (norm_nonneg _).trans ht
  have hL := h.unit
  have hf := fee_pos H 3
  refine ⟨?_,fun _ _ => le_rfl,?_,?_⟩
  · intro Y hy Z _ hc
    have hn : ¬ (lattice H).Apart Y Z := by
      rcases hc with rfl|hh
      · obtain ⟨y,hY⟩ := (Packet.piece_connected hH hy).1
        exact fun ha => ha y hY y hY (.inl rfl)
      exact hh
    obtain ⟨i,hi,b,hb,hd⟩ := (contact_iff hH).mp hn
    refine ⟨i,hi,b,mem_image.mpr ⟨b-i,?_,sub_add_cancel ..⟩,hb⟩
    exact Critical.mem_box_norm.mpr ((norm_sub_rev _ _).trans_le (hd.trans (Nat.le_ceil H)))
  · intro x
    have hn : ((neighbors H x).card:ℝ) ≤ degree H :=
      (Nat.cast_le.mpr (card_image_le (s := box ⌈H⌉₊) (f := fun z => z+x))).trans
        (le_max_right ..)
    exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans h.volume
  intro x
  simp only [id_eq]
  refine (h.weighted (X := X) (t := t) (j := j) (f := fun Y => ‖charge t z Y‖)
    hH ht ?_ x).trans ?_
  · intro Y hy
    rw [charge,Packet.weight,norm_mul,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hz _ hy) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_of_le_one_right hL.le
    (pow_le_one₀ (by norm_num) (by norm_num))) ht (norm_nonneg _) hL.le) hf.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
