module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Terminal

/-! The ordinary recipe and a precharged sequence of supported tokens follow the same derivative recursion when tested on corresponding diagrams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed

open Finset Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Support (Fiber)
open Shield.Frontier.Letter.Activation (Record)
open Shield.Frontier.Letter.Activation.Record (tokens tokens_operation)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ : Wide}
    {X : Finset Site} {g : Group3}
    {D E : Insertion F u r X η θ B} {n k l : ℕ}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Source F u r θ V)
    {w : V} {x : ℕ → N (Token F u r X)} {t : ℝ}
set_option maxHeartbeats 500000

theorem Rotates.input (ho : Rotates g D E)
    (hw : Related θ g (t^l • x l) (S.seed X l (fun _ => w)))
    (hk : k ≤ n) (m : ℕ) :
    Related (width D.room (max n X.card) k) g
      ((tokens D).physical x t n l k m)
      ((E.operation n).jet (S.seed X l) k m (fun _ => w)) := by
  induction k generalizing m with
  | zero =>
    simp only [Record.physical,Record.history,Operation.jet,width_zero]
    split
    · exact hw
    rw [smul_zero]
    exact related_zero
  | succ k ih =>
    have ht : k < max n X.card := hk.trans (le_max_left _ _)
    rw [(tokens D).physical_follows x t n l k hk m,Precision.Shuffle.advance,tokens_operation,
      Operation.jet_successor]
    refine Related.add (Related.smul ?_ _) (related_sum fun i _ => ?_)
    · exact related_pass D E ht (ih (by omega) _)
    simp only [Insertion.operation,dite_eq_left ht]
    exact ho.channel (le_max_right _ _) (le_max_right _ _) ht i (ih (by omega) _)

theorem exit_select (D : Insertion F u r X η θ B)
    (n k : ℕ) (z : N (Token F u r X)) :
    select F u r X ((tokens D).exit n k z) =
      drop F u r X (width_lower D.room (max n X.card) k) (select F u r X z) := by
  apply N.ext
  intro f
  change N.eval _ (select F u r X ((tokens D).lower _ z)) f = _
  simp only [select,Record.lower,drop,N.eval_push]
  refine congrArg _ (Table.ext fun w => ?_)
  simp only [N.pull_apply,id_eq]
  rw [mul_left_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed
end
