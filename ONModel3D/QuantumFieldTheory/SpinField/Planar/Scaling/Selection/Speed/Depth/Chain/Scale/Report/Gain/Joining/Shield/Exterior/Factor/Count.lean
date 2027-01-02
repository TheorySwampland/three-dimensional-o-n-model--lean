module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Factor.Touch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Count all retained activation sets by a weight per address, uniformly in the containing volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open Stress.Fixed.Construction.Mesh.Root (embed)
variable {U A H : Finset Site}

open Critical (mem_box_norm)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Real (exp exp_pos)
variable {d m : ℕ}

def credit (d : ℕ) := 1 / ((box d).card + 1:ℝ)
def unitCost (d : ℕ) := credit d / exp 1
def population (r u : ℝ) (Y X S : Finset Site) (m : ℕ) :=
  S.powerset.filter fun A => A.card ≤ m ∧ Reached r u Y X A

theorem credit_pos (d : ℕ) : 0 < credit d := by unfold credit; positivity

theorem unitCost_pos (d : ℕ) : 0 < unitCost d :=
  div_pos (credit_pos _) (exp_pos _)

theorem unitCost_le (d : ℕ) : unitCost d ≤ 1 := by
  rw [unitCost,div_le_iff₀ (exp_pos _),one_mul]
  refine le_trans ?_ (Real.one_le_exp zero_le_one)
  rw [credit,div_le_iff₀ (by positivity),one_mul]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem capacity (d : ℕ) : (box d).card * credit d ≤ 1 := by
  rw [credit,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
  exact le_add_of_nonneg_right zero_le_one

theorem box_price (hr : 0 < r) (hd : u+u ≤ r*d)
    (X Y S : Finset Site) (m : ℕ) :
    (∑ A ∈ population r u Y X S m, unitCost d ^ A.card) ≤ exp ((X.card:ℝ)+Y.card) := by
  have hv := (credit_pos d).le
  have hh : ∀ i ∈ S, unitCost d * exp (∑ _ ∈ vicinity d i, credit d) ≤ credit d := by
    intro i _
    rw [sum_const,nsmul_eq_mul]
    have he := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (near_card d i)) hv).trans
      (capacity d)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
      (unitCost_pos d).le).trans_eq (div_mul_cancel₀ _ (exp_pos _).ne')
  have hp := attached_bound (w := fun _ => unitCost d) (p := fun _ => credit d)
    (E := vicinity d) (fun _ => (unitCost_pos d).le) (fun _ => hv) hh (anchors d X Y)
  refine le_trans ?_ (hp.trans (Real.exp_le_exp.mpr ?_))
  · simp only [attached,prod_const]
    refine sum_le_sum_of_subset_of_nonneg (fun A ha => ?_)
      (fun A _ _ => pow_nonneg (unitCost_pos d).le _)
    obtain ⟨hA,_,h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hA,h.attached hr hd⟩
  rw [sum_const,nsmul_eq_mul]
  let _ : DecidableEq Site := fun _ _ => Classical.propDecidable _
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans
    (anchors_card d X Y))) hv).trans ?_
  rw [Nat.cast_mul,Nat.cast_add,mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (capacity d)

theorem population_bound (hr : 0 < r) (hd : u+u ≤ r*d)
    (X Y S : Finset Site) (m : ℕ) :
    ((population r u Y X S m).card:ℝ) ≤ exp ((X.card:ℝ)+Y.card) * (unitCost d)⁻¹ ^ m := by
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos (unitCost_pos _) _),← nsmul_eq_mul,
    ← sum_const]
  refine le_trans ?_ (box_price hr hd X Y S m)
  exact sum_le_sum fun A hA =>
    pow_le_pow_of_le_one (unitCost_pos _).le (unitCost_le _) (mem_filter.mp hA).2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
