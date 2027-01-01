module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Record
import Mathlib.Tactic.Positivity

/-! Let the auxiliary coordinates survive width changes unchanged.
The derivative can change the stored configuration but can increase
its number of active positions by at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l n : ℕ}

namespace Record

variable (D : Record F W η θ B X)

def channel (hx : X.card ≤ n) (hk : k < n) (i : ℕ) :
    Acceleration.Start.Channel W W (n * Acceleration.Start.factor B (θ.val-η.val) ^ (i+1)) where
  run w := damp F ((θ.val-η.val)/n) (D.graph w) • D.run (Acceleration.Start.width D.room n (k+1)) i w
  test f := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    exact ((measurable_damp _ _).comp D.measured).mul
      (D.test _ _ _)
  nonneg := by
    have := factor_one D.one (sub_pos.mpr D.room)
    positivity
  cost w := by
    have hp : 0 ≤ damp F ((θ.val-η.val)/n) (D.graph w) := (Real.exp_pos _).le
    rw [norm_smul_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left
      (D.cost _ (width_lower ..) (width_upper ..) _ _) hp).trans
      (damp_loss D.one (sub_pos.mpr D.room) (Nat.zero_lt_of_lt hk) hx _ _ _)

theorem channel_mem (hx : X.card ≤ n) (hk : k < n) (i : ℕ)
    {μ : N W} (hμ : μ ∈ grade D.used l) :
    (D.channel hx hk i).push μ ∈ grade D.used (l+1) := by
  intro f hf
  rw [Acceleration.Start.Channel.push_eval]
  apply hμ
  intro w hw
  change N.eval _ (damp F ((θ.val-η.val)/n) (D.graph w) •
    D.run (Acceleration.Start.width D.room n (k+1)) i w) f = 0
  rw [map_smul,_root_.smul_apply]
  exact smul_eq_zero_of_right _ (D.support _ i w f (fun x h => hf x
    (h.trans (Nat.succ_le_succ hw))))

def pass (n : ℕ) : N W →L[ℝ] N W :=
  N.push id (fun w => damp F ((θ.val-η.val)/n) (D.graph w))
    measurable_id ((measurable_damp _ _).comp D.measured)
    zero_le_one (fun _ => damp_bound _ (div_nonneg (sub_nonneg.mpr D.room.le)
      (Nat.cast_nonneg _)) _)

theorem pass_bound (n : ℕ) : ‖D.pass n‖ ≤ 1 := N.norm_push_le _ _ _ _ _ _

theorem pass_mem (n : ℕ) {μ : N W} (hm : μ ∈ grade D.used l) :
    D.pass n μ ∈ grade D.used (l+1) := by
  intro f hf
  rw [pass,N.eval_push]
  apply hm
  intro w hw
  rw [N.pull_apply,id_eq,hf w (hw.trans (Nat.le_succ _)),mul_zero]

def operation (n : ℕ) : Operation (N W) where
  relax _ := D.pass (max n X.card)
  insert k i := if hk : k < max n X.card then
    (D.channel (le_max_right n X.card) hk i).push else 0

theorem operation_local (n : ℕ) :
    (D.operation n).Local (grade D.used) where
  relax := fun _ _ _ h => D.pass_mem _ h
  insert := by
    intro k i l μ h
    simp only [operation]
    split
    · exact D.channel_mem _ _ i h
    · exact (grade D.used _).zero_mem

theorem operation_expense (hn : X.card ≤ n) :
    (D.operation n).Expense n (Acceleration.Start.factor B (θ.val-η.val)) where
  one := factor_one D.one (sub_pos.mpr D.room)
  relax := fun _ _ => D.pass_bound _
  insert := by
    intro k hk i
    have hl : k < max n X.card := hk.trans_le (le_max_left _ _)
    simp only [operation,dite_eq_left hl]
    exact (D.channel (le_max_right _ _) hl i).bound.trans_eq
      (congrArg (fun t : ℕ => t * Acceleration.Start.factor B (θ.val-η.val)^(i+1)) (max_eq_left hn))

end Record

end Activation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
