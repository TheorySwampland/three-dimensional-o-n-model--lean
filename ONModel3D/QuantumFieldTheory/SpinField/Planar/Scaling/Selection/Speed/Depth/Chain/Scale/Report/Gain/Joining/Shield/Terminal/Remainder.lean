module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Part
import Mathlib.Tactic.NormNum

/-! Bound the entire last-level remainder by the true activity price. The constant is independent of the retained locations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open Exterior (Reading Separation)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y Z : Finset Site} {O : Family}

set_option maxHeartbeats 900000
open Register (lattice Packet)
open Translation.Packet (packets mem_packets)
open Translation.Vacuum (distant)
open Parent (Length Entries)
open Cluster (Scheme)
variable {H δ : ℝ} {m n : ℕ} {A : Type} [Fintype A]
    {D : Finset (Finset Site)} {U B : Finset Site}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)

local notation "v₀" => r*(1/2+δ)

open Roster (Words pull)
open Raise (Touched)

variable (η : Wide) (hB : B ⊆ U) (hd : D ∈ packets H (available H U B))
    (old : Words A B → Space F (r*(1/2+δ)) r B)
    (d : Entries A F (r*(1/2+δ)) r) (W : A → Mass F u)
variable (T : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ) (f : Words A U → ℝ)

open Real (exp)
open Shield.Terminal (active_small letterPrice letterPrice_pos idle_price entry)
open Translation.Packet (empty_packet)
variable {K q t : ℝ}

def terminalRate (F : Frame κ) (A : Type) [Fintype A] (η : Wide)
    (r K H : ℝ) (U : Finset Site) :=
  (2:ℝ)^(labels H U).card * rateFactor F A η r K U

theorem terminalRate_nonneg (F : Frame κ) (A : Type) [Fintype A] (η : Wide)
    (r K H : ℝ) (U : Finset Site) : 0 ≤ terminalRate F A η r K H U :=
  mul_nonneg (pow_nonneg (by norm_num) _)
    (mul_nonneg (Nat.cast_nonneg _) (amount_pos ..).le)

theorem packet_card (H : ℝ) (U B : Finset Site) :
    (packets H (available H U B)).card ≤ 2^(labels H U).card := by
  rw [← card_powerset]
  refine card_le_card fun _ hd => mem_powerset.mpr ?_
  exact fun _ hx => (mem_filter.mp ((mem_packets.mp hd).1 hx)).1

theorem read_close (hq : 1 ≤ q) (ha : Fast.On q (labels H U) d t)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hK : Activity.size W ≤ K) (hf : ∀ x, |f x| ≤ 1) :
    |read g l η hB old d W T f -
      part g l η hB old d W T f (empty_packet H (available H U B))| ≤
        ‖T‖ * Activity.size old * (terminalRate F A η r K H U * t) := by
  let S := packets H (available H U B)
  let p : ↥S := ⟨∅,empty_packet ..⟩
  let a (D : ↥S) := part g l η hB old d W T f D.property
  let C := ‖T‖ * Activity.size old * (rateFactor F A η r K U * t)
  have hc : 0 ≤ C := mul_nonneg
    (mul_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (amount_pos ..).le) ht)
  have he (D : ↥S) (hx : D ∈ univ.erase p) : |a D| ≤ C := by
    have hn : D.val ≠ ∅ := fun h => (mem_erase.mp hx).1 (Subtype.ext h)
    exact part_small g l η hB D.property old d W T f hq ha ht ht'
      (ne_empty_iff_nonempty.mp hn) hK hf
  have hn : ((univ.erase p).card:ℝ) ≤ 2^(labels H U).card := by
    have h : (univ.erase p).card ≤ 2^(labels H U).card :=
      (card_erase_le ..).trans (by rw [card_univ,Fintype.card_coe]; exact packet_card ..)
    exact_mod_cast h
  change |(∑ D, a D) - a p| ≤ _
  rw [← sum_erase_eq_sub (mem_univ p)]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum he).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hn hc).trans_eq ?_
  unfold C terminalRate
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
