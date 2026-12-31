module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Jet

/-! Use the same width subdivision as for the unmarked graph.
Only a genuine insertion can change the recorded set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (tag chart Token measurable_tag measurable_chart)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site}
    {η θ : Wide} {l k m n : ℕ}

open Acceleration.Start (Channel Operation damp damp_loss damp_bound measurable_damp
  width width_lower width_upper factor_one)

namespace Bare

variable (D : Bare F u r X η θ B)

def channel (hx : X.card ≤ n) (hk : k < n) (i : ℕ) :
    Channel (Mark F u r X) (Mark F u r X)
      (n * Acceleration.Start.factor B (θ.val-η.val) ^ (i+1)) where
  run w := damp F ((θ.val-η.val)/n) w.2.val • D.visit (width D.room n (k+1)) i w
  test f := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    exact ((measurable_damp _ _).comp (measurable_subtypeVal.comp measurable_snd)).mul
      (D.test_visit _ _ _)
  nonneg := by
    have := factor_one D.one (sub_pos.mpr D.room)
    positivity
  cost w := by
    have hp : 0 ≤ damp F ((θ.val-η.val)/n) w.2.val := (Real.exp_pos _).le
    rw [norm_smul_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left
      (D.visit_bound _ (width_lower ..) (width_upper ..) _ _) hp).trans
      (damp_loss D.one (sub_pos.mpr D.room) (Nat.zero_lt_of_lt hk) hx _ _ _)

theorem channel_mem (hx : X.card ≤ n) (hk : k < n) (i : ℕ)
    {μ : N (Mark F u r X)} (hμ : μ ∈ flag F u r X l) :
    (D.channel hx hk i).push μ ∈ flag F u r X (l+1) := by
  intro f hf
  rw [Channel.push_eval]
  apply hμ
  intro w hw
  change N.eval _ (damp F ((θ.val-η.val)/n) w.2.val •
    D.visit (width D.room n (k+1)) i w) f = 0
  rw [map_smul,_root_.smul_apply]
  exact smul_eq_zero_of_right _ (D.visit_mem _ i w f (fun x h => hf x
    (h.trans (Nat.succ_le_succ hw))))

def pass (n : ℕ) : N (Mark F u r X) →L[ℝ] N (Mark F u r X) :=
  N.push id (fun w => damp F ((θ.val-η.val)/n) w.2.val)
    measurable_id ((measurable_damp _ _).comp (measurable_subtypeVal.comp measurable_snd))
    zero_le_one (fun _ => damp_bound _ (div_nonneg (sub_nonneg.mpr D.room.le)
      (Nat.cast_nonneg _)) _)

theorem pass_bound (n : ℕ) : ‖D.pass n‖ ≤ 1 := N.norm_push_le _ _ _ _ _ _

theorem pass_mem (n : ℕ) {μ : N (Mark F u r X)} (hm : μ ∈ flag F u r X l) :
    D.pass n μ ∈ flag F u r X l := by
  intro f hf
  rw [pass,N.eval_push]
  apply hm
  intro w hw
  rw [N.pull_apply,id_eq,hf w hw,mul_zero]

def operation (n : ℕ) : Operation (N (Mark F u r X)) where
  relax _ := D.pass (max n X.card)
  insert k i := if hk : k < max n X.card then
    (D.channel (le_max_right n X.card) hk i).push else 0

theorem support (n : ℕ) : Support (D.operation n) (flag F u r X) where
  mono := flag_mono
  relax := fun _ _ _ h => D.pass_mem _ h
  insert := by
    intro k i l μ h
    simp only [operation]
    split
    · exact D.channel_mem _ _ i h
    · exact (flag _ _ _ _ _).zero_mem

theorem expense (hn : X.card ≤ n) :
    (D.operation n).Expense n (Acceleration.Start.factor B (θ.val-η.val)) where
  one := factor_one D.one (sub_pos.mpr D.room)
  relax := fun _ _ => D.pass_bound _
  insert := by
    intro k hk i
    have hl : k < max n X.card := hk.trans_le (le_max_left _ _)
    simp only [operation,dite_eq_left hl]
    exact (D.channel (le_max_right _ _) hl i).bound.trans_eq
      (congrArg (fun t : ℕ => t * Acceleration.Start.factor B (θ.val-η.val)^(i+1))
        (max_eq_left hn))

end Bare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
