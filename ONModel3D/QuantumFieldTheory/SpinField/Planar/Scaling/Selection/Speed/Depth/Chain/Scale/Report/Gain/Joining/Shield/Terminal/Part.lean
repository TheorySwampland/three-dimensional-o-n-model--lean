module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Idle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Terminal

/-! At the final level every nonempty packet is small even with the retained test and the original signed graph still present. -/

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

def amount (F : Frame κ) (η : Wide) (r K : ℝ) (U : Finset Site) :=
  exp η.val * letterPrice F η r K U

theorem amount_pos (F : Frame κ) (η : Wide) (r K : ℝ) (U : Finset Site) :
    0 < amount F η r K U :=
  mul_pos (Real.exp_pos _) (letterPrice_pos ..)

theorem board_small (hq : 1 ≤ q) (ha : Fast.On q (labels H U) d t)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hD : D.Nonempty) (hK : Activity.size W ≤ K)
    (x : Words A U) :
    ‖board g l η hB hd old d W x‖ ≤ Activity.size old * (amount F η r K U * t) := by
  have hs : D ⊆ labels H U := fun _ hx => (mem_filter.mp ((mem_packets.mp hd).1 hx)).1
  have h₁ := active_small g η (mem_packets.mp hd).2 d hq ha hs ht ht' hD (touches hd x)
  have h₂ := idle_price g η l.small l.lattice W hK
    (show vacant U B D ⊆ U from sdiff_subset) (rests B D x)
  have hb := entry old (pull hB x)
  refine (board_bound g l η hB hd old d W x).trans ?_
  refine (mul_le_mul (mul_le_mul hb h₁ (norm_nonneg _) ((norm_nonneg _).trans hb))
    h₂ (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hb)
      (mul_nonneg (Real.exp_pos _).le ht))).trans_eq ?_
  unfold amount
  ac_rfl

def rateFactor (F : Frame κ) (A : Type) [Fintype A] (η : Wide) (r K : ℝ) (U : Finset Site) :=
  (Fintype.card (Words A U) : ℝ) * amount F η r K U

theorem part_small (hq : 1 ≤ q) (ha : Fast.On q (labels H U) d t)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hD : D.Nonempty) (hK : Activity.size W ≤ K)
    (hf : ∀ x, |f x| ≤ 1) :
    |part g l η hB old d W T f hd| ≤
      ‖T‖ * Activity.size old * (rateFactor F A η r K U * t) := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hh (x : Words A U) :
      |T (board g l η hB hd old d W x) * f x| ≤
      ‖T‖ * (Activity.size old * (amount F η r K U * t)) := by
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hf x)).trans ?_
    rw [← Real.norm_eq_abs]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (board_small g l η hB hd old d W hq ha ht ht' hD hK x) (norm_nonneg _))
  refine (sum_le_sum fun x _ => hh x).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,rateFactor]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
