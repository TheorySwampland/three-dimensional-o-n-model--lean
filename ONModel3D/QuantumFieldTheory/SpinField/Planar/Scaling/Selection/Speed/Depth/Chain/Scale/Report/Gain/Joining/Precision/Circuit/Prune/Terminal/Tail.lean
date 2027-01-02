module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Remainder

/-! Estimate the last nonempty packets directly from the physical activity bounds at the top box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Slot (Mass)
open Support (Space Fiber)
open Roster (Words)
open Raise (Touched)
open Board (available)
open Parent (Length Entries)
open Cluster (site)
open Translation.Packet (packets mem_packets empty_packet)
open Exterior (Reading)
open scoped Classical

variable {κ C : Type} {F : Frame κ} {u r H δ : ℝ} {m n : ℕ} {B X : Finset Site}
    {E : Finset (Finset Site)} (g : Cluster.Scheme F u r H δ m n)
    (l : Length F u r δ) (η : Wide) (hB : B ⊆ X)
    (hd : E ∈ packets H (available H X B))
    (d : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u)
    (Q : Space F (r*(1/2+δ)) r X →L[ℝ] ℝ)

local notation "v₀" => r*(1/2+δ)
local notation "E₀" => And.right (mem_packets.mp hd)
local notation "V₀" => Board.vacant X B E
local notation "T₀" => Board.RoomFor.restrictLeft (Board.ready g l hB hd) η Q
set_option maxHeartbeats 1250000

variable [Fintype C] {q t A P : ℝ}

include hd in
theorem last_cost (hq : 1 ≤ q) (ha : Fast.On q (labels H X) d t) (ht : 0 ≤ t)
    (hs : t ≤ 1) (hE : E.Nonempty) :
    ∏ Y ∈ E, Activity.size (d Y) ≤ t := by
  refine le_trans ?_ ((pow_le_pow_of_le_one ht hs (card_pos.mpr hE)).trans_eq (pow_one _))
  rw [← prod_const]
  refine prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) fun Y hy => ?_
  have hh := ha Y (mem_filter.mp ((mem_packets.mp hd).1 hy)).1
  exact le_trans (le_mul_of_one_le_left (sum_nonneg fun _ _ => norm_nonneg _)
    (one_le_pow₀ (one_le_pow₀ hq))) hh

local notation "P₁" => packets H (available H X B)

theorem charge_packets (f : ↥(P₁) → ℝ) (hP : 0 ≤ P)
    (h₀ : |f ⟨∅,empty_packet ..⟩| ≤ A)
    (h₁ : ∀ p : ↥(P₁), p.val.Nonempty → |f p| ≤ P) :
    |∑ p, f p| ≤ A + (2:ℝ)^(labels H X).card * P := by
  let p : ↥(P₁) := ⟨∅,empty_packet ..⟩
  have hn : ((univ.erase p).card:ℝ) ≤ 2^(labels H X).card := by
    have h : (univ.erase p).card ≤ 2^(labels H X).card :=
      (card_erase_le ..).trans (by rw [card_univ,Fintype.card_coe]; exact Board.packet_card ..)
    exact_mod_cast h
  rw [← add_sum_erase _ _ (mem_univ p)]
  refine (abs_add_le ..).trans (add_le_add h₀ ((abs_sum_le_sum_abs ..).trans ?_))
  refine (sum_le_sum fun q hq => h₁ q (ne_empty_iff_nonempty.mp
    (fun he => (mem_erase.mp hq).1 (Subtype.ext he)))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hn hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal
end
