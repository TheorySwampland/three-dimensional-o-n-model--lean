module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Expense

/-! The same subdivision pays for explicit coefficient derivatives and for registered graph insertions. Use at least as many intervals as there are sites so that the recurrence also acts on the entire volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

open MeasureTheory
open Support (Carrier Fiber Space point)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (price price_pos)

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X Y : Finset Site}
    {η θ : Wide}


namespace Insertion

variable {B : ℝ} (D : Insertion F u r X η θ B)

def pass (n : ℕ) : N (Token F u r X) →L[ℝ] N (Token F u r X) :=
  N.push id (fun w => damp F ((θ.val-η.val)/n) (chart w).val)
    measurable_id ((measurable_damp _ _).comp (measurable_subtypeVal.comp measurable_chart))
    zero_le_one (fun _ => damp_bound _ (div_nonneg (sub_nonneg.mpr D.room.le)
      (Nat.cast_nonneg _)) _)

theorem pass_bound (n : ℕ) : ‖D.pass n‖ ≤ 1 := N.norm_push_le _ _ _ _ _ _

theorem pass_mem (n : ℕ) {μ : N (Token F u r X)} (hm : μ ∈ grade F u r X l) :
    D.pass n μ ∈ grade F u r X (l+1) := by
  intro f hf
  rw [pass,N.eval_push]
  apply hm
  intro w hw
  rw [N.pull_apply,id_eq,hf w (hw.trans (Nat.le_succ _)),mul_zero]

def operation (n : ℕ) : Operation (N (Token F u r X)) where
  relax _ := D.pass (max n X.card)
  insert k i := if hk : k < max n X.card then
    (D.channel (le_max_right n X.card) hk i).push else 0

theorem operation_local (n : ℕ) :
    (D.operation n).Local (grade F u r X) where
  relax := fun _ _ _ h => D.pass_mem _ h
  insert := by
    intro k i l μ h
    simp only [operation]
    split
    · exact D.channel_mem _ _ i h
    · exact (grade _ _ _ _ _).zero_mem

theorem operation_expense (hn : X.card ≤ n) :
    (D.operation n).Expense n (factor B (θ.val-η.val)) where
  one := factor_one D.one (sub_pos.mpr D.room)
  relax := fun _ _ => D.pass_bound _
  insert := by
    intro k hk i
    have hl : k < max n X.card := hk.trans_le (le_max_left _ _)
    simp only [operation,dite_eq_left hl]
    exact (D.channel (le_max_right _ _) hl i).bound.trans_eq
      (congrArg (fun t : ℕ => t * factor B (θ.val-η.val)^(i+1)) (max_eq_left hn))

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
