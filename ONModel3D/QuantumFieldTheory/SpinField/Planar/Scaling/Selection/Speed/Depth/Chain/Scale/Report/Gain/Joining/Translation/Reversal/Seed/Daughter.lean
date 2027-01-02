module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Respond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Depth

/-! At every site of the added complete levels, the unpriced child signal equals the corresponding iteration of the true private channel on the fine sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Finset MeasureTheory Reference Critical
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band
open Recovery.Layer.Band.Tree (child)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m : ℕ} {L : Experiment.Layout m} {i k : ℕ}

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem output_below (P : Reference.Sensor (Field 2) B) (H : Word B m → Law B)
    (ω : Field 2) (L : Experiment.Layout m) {n : ℕ} (hi : i ≤ n)
    (z : Site) (hz : (i,z) ∈ (L.grow n).nodes) :
    (fixedRows P (L.grow n) H ω).output H (Cut.neutral (L.grow n)) i z =
      ((Tree.push (fun _ => H))^[i+1] (P.read ω)) z := by
  induction i generalizing z with
  | zero =>
    have hz' := ((L.grow n).base _).mp hz
    rw [Experiment.Rows.output,Experiment.Rows.start,dite_eq_left hz']
    rfl
  | succ i ih =>
    rw [Experiment.Rows.output,Function.iterate_succ_apply',Tree.push]
    refine congrArg (fun g => (Law.array g).bind H) (funext fun d => ?_)
    rw [ih (by omega) _ ((L.grow n).closed i z hz d),L.below hi]

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem daughter_below (P : Reference.Sensor (Field 2) B) (H : Word B m → Law B)
    (ω : Field 2) (L : Experiment.Layout m) (z : Site)
    (hz : (k+1,z) ∈ (L.grow (k+1)).nodes) :
    daughterLaw H (fixedRows P (L.grow (k+1)) H ω) (Cut.neutral (L.grow (k+1))) ⟨(k+1,z),hz⟩ =
      Law.array (fun d => ((Tree.push (fun _ => H))^[k+1] (P.read ω)) (child m z d)) := by
  rw [daughterLaw]
  refine congrArg Law.array (funext fun d => ?_)
  rw [output_below P H ω L (Nat.le_succ k) _ ((L.grow (k+1)).closed k z hz d),
    L.below k.lt_succ_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
