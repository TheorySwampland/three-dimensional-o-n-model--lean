module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Tree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Iterate

/-! Pack independent daughter values and apply the true rule. The result remains a product of the updated site laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Finset Critical Reference
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Local Strict window window_iff)
open Carrier (inside splice discrepancy border)
open Meet.Reading (project)
open Meet.Mixing (mean)
local notation "LettersOn" => Chain.Scale.Report.Gain.Trace.Pattern
open scoped Classical
open Joining.Passage.Prediction (apply apply_bound mean_bound Accurate Probe sample replace)
open Magnetic.Word.Random (Kernel)
open UniqueCFT.Report (Law)
open Carrier.Balance (batch)
open Stress.Fixed.Construction.Mesh.Root
open Block (width region index)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Trace (Buffered Fixed pack Packed cells_pack)
open Joining.Passage.Prediction (route charge)
open Carrier.Tier (Route)
open Meet.Taylor (table)

variable {A Y : Type} [Fintype A] {m n H : ℕ} {V I O W T : Finset Site} {E D c κ : ℝ}
    {K : Channel (width m) A}

open Recovery.Layer.Band.Tree (push child)
open Chain.Scale.Report.Gain.Trace (address)

theorem step_average (hc : Meet.Mixing.Interior K) (V : Finset Site)
    (p : Site → Law A) (f : LettersOn A V → ℝ) :
    (Law.array fun j : ↥(region 0 m V) => p j.val).mean (fun x =>
      (batch (Meet.Terminal.rule hc 0) (pack m V x)).mean f) =
      (Law.array fun i : ↥V => push (Meet.Terminal.rule hc) p i.val).mean f := by
  let q := fun i : ↥V => Law.array fun d : ↥(box m) => p (child m i.val d)
  have he : (Law.array q).bind (batch (Meet.Terminal.rule hc 0)) =
      Law.array fun i : ↥V => push (Meet.Terminal.rule hc) p i.val :=
    Law.array_bind q (fun _ => Meet.Terminal.rule hc 0)
  rw [← he,Law.bind_mean]
  refine Fintype.sum_equiv (pack m V) _ _ (fun x => congrArg (· * _) ?_)
  have h := Fintype.prod_equiv (address m V)
    (fun j => (p (child m j.1.val j.2)).mass (pack m V x j.1 j.2))
    (fun i => (p i.val).mass (x i)) (fun _ => rfl)
  rw [Fintype.prod_prod_type] at h
  exact h.symm

theorem tree_average (hc : Meet.Mixing.Interior K) (hw : W ⊆ V) (n : ℕ)
    (p : Site → Law A) (f : LettersOn A W → ℝ) :
    (Law.array fun j : ↥(canvas m V n) => p j.val).mean (tree hc hw n f) =
      (Law.array fun i : ↥W => (push (Meet.Terminal.rule hc))^[n] p i.val).mean f := by
  induction n generalizing p with
  | zero =>
    exact Joining.Passage.Prediction.batch_restrict hw (fun i : ↥V => p i.val) id f
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (step_average hc _ p (tree hc hw n f)).trans (ih _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
