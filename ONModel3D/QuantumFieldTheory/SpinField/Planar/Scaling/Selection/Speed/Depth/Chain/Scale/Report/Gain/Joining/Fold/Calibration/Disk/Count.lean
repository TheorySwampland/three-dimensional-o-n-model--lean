module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Fringe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Cone
import Mathlib.Tactic.Positivity

/-! Count the inverse markings by their actual site codes inside a finite band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History

open Reference Finset Filter Metric
open Acceleration.Register
open Vacuum (pieces blocks distant)
open Packet (Reading labels packets mem_packets grid seedRegister remaining)
open Turn
open Turn.Draw (Marked)
open Average (branches nextMark remainder)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {m j n N k p ℓ i : ℕ} {H r u δ B c : ℝ} {t α : ℂ}
    {U U' : ℕ → Finset Site} {M W X Y : Finset Site}
    {S D T V P D' : Finset (Finset Site)} {v : Marked}
    {b z z' : Reading}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Packet (central inside contains radius fringe stride visible Guard)
open Precision.Count (Connected)
open Shield.Frontier.Letter (Attached)
open Vacuum (edges hits)

def markings (n : ℕ) := 2 ^ (2^n*n)

theorem markings_bound {A : Finset Marked} {Z : Finset Site}
    (hn : Z.card ≤ n) (h : ∀ v ∈ A, support v.1 ⊆ Z) :
    A.card ≤ markings n := by
  have hc : A.image Draw.code ⊆ (Z.powerset ×ˢ Z).powerset := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    refine mem_powerset.mpr ?_
    intro i hi
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hi
    have he := (subset_support hX).trans (h v hv)
    exact mem_product.mpr ⟨mem_powerset.mpr he,he (Draw.pick_mem v.2 hX)⟩
  rw [← card_image_of_injOn Draw.code_injective.injOn]
  refine (card_le_card hc).trans ?_
  rw [card_powerset,card_product,card_powerset,markings]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hn) hn)

def active (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (M : Finset Site) (i : ℕ) :=
  (branches m H S M).filter fun v => size v.1 ≤ i

def branchCount (m : ℕ) (H : ℝ) (p k : ℕ) :=
  markings (p * (box (Packet.radius m H k)).card)

theorem active_bound (hH : 0 ≤ H) (hp : M.card ≤ p) (hi : i ≤ k) :
    (active m H S M i).card ≤ branchCount m H p k :=
  markings_bound ((Packet.fringe_card m H k M).trans (Nat.mul_le_mul_right _ hp))
    fun _ h => support_subset hH (mem_filter.mp h).1 ((mem_filter.mp h).2.trans hi)

def coverRadius (m : ℕ) (H : ℝ) : ℕ := ⌈(m:ℝ)+54*H⌉₊

def choiceCount (m : ℕ) (H : ℝ) (k : ℕ) :=
  markings (k * (box (coverRadius m H)).card)

theorem choices_bound (hH : 0 ≤ H) (hy : Y.card ≤ k) :
    (Draw.choices m H S Y).card ≤ choiceCount m H k := by
  let Z := Y.biUnion fun i => StatisticalMechanics.move
    (Block.center 0 m i) (box (coverRadius m H))
  have hz : Z.card ≤ k * (box (coverRadius m H)).card := by
    apply le_trans card_biUnion_le
    simp only [StatisticalMechanics.move,card_map,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hy
  refine markings_bound hz fun a ha x hx => ?_
  obtain ⟨_,hc,rfl⟩ := Draw.mem_choices.mp ha
  obtain ⟨X,hX,hx⟩ := mem_support.mp hx
  obtain ⟨y,hy,hd⟩ := Draw.covered a.2 hX (hc.1.connected X hX) hH m hx
  rw [dist_eq_norm] at hd
  exact mem_biUnion.mpr ⟨y,Draw.subset_output m a.2 hX hy,
    (Block.mem_move_box ..).mpr (hd.trans (Nat.le_ceil _))⟩

theorem count (ht : Acceleration.Register.Packet H T) (hk : size T ≤ k)
    (hH : 0 ≤ H) :
    Fintype.card (Draw.Choice m H S T) ≤ choiceCount m H k ^ k := by
  unfold Draw.Choice
  rw [Fintype.card_pi]
  refine (le_trans (b := ∏ _ : ↥T, choiceCount m H k) (Finset.prod_le_prod (fun Y _ => ?_)) ?_)
  · rw [Fintype.card_coe]
    exact choices_bound hH ((Packet.member_size Y.property).trans hk)
  rw [prod_const,card_univ,Fintype.card_coe]
  exact Nat.pow_le_pow_right (by unfold choiceCount markings; positivity)
    ((Packet.card_le_size ht).trans hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History
end
