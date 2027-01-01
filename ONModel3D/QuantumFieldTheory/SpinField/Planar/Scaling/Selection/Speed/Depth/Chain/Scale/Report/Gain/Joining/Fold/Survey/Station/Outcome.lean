module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Restrict

/-! The test on the packed word computes the expectation of the original finite outcome, with no change of conditioning. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction

open Finset Reference Critical
open Stress.Fixed.Construction.Mesh.Root
open Block (width mem_move_box)
open Radial.Magnetic.Word.Cluster (Cell)
open Recovery.Layer.Band.Tree (index_iff combine)
open scoped Classical

variable {a : Cell} {h d N m : ℕ} {S : Finset Site}

open Recovery.Letter (Word)
open Meet.Reading (project)
open Radial.Magnetic.Word.Track (report Sides)
open Radial.Magnetic.Word.Random (Kernel)
open Radial.Magnetic.Word.Latent (triple outcome)
open Trace (Local)
open UniqueCFT.Report (Law)
open Carrier.Balance (batch)
open MeasureTheory

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {V W : Finset Site} {K : Channel (width m) A}
    {F : Kernel (Trace.Pattern A S) I}
    {G : Kernel (Trace.Pattern A S × Trace.Pattern A (a.rim h)) J}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {u : Letters (Word A m)}

omit [MeasurableSingletonClass A] in
theorem outcome_test (q : Letters A) {B : Type} [Fintype B] (D : Kernel (Trace.Pattern A S) B)
    (F : Kernel (Trace.Pattern A S) I) (G : Kernel (Trace.Pattern A S × B) J)
    (f : B × I × J → ℝ) :
    (∑ t, outcome q (triple D (F.along Prod.fst) G) t * f t) =
      ∑ x, entries q S x * apply D x (fun b => apply F x (fun i =>
        apply G (x,b) fun j => f (b,i,j))) := by
  unfold outcome
  simp only [sum_mul]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type,triple,Radial.Magnetic.Word.Latent.add,Kernel.pair,
    Kernel.along,Function.comp_apply,apply,mul_sum,mul_assoc]

theorem observed (hc : Meet.Mixing.Interior K) (hp : Trace.Packed p u)
    (hu : Trace.Strict u) (hs : S ⊆ Block.region 0 m V) (hw : a.rim h ⊆ V)
    (ha : K.support (a.rim h) ⊆ S)
    (f : Trace.Pattern A (a.rim h) × I × J → ℝ) :
    sample (Meet.Taylor.table u hu V) (Meet.Terminal.rule hc 0)
      (record (project hw) (F.along (unpack hs)) (G.along (Prod.map (unpack hs) id)) f) =
      ∑ t, outcome p (triple (Radial.Magnetic.Word.Track.report ha) (F.along Prod.fst) G) t * f t := by
  rw [outcome_test,sample,Law.mean]
  simp only [Meet.Taylor.table]
  rw [← hp.sum,← Trace.entries_project p hs]
  refine sum_congr rfl fun x _ => congrArg (entries p _ x * ·) ?_
  change (batch (Meet.Terminal.rule hc 0) (Trace.pack m V x)).mean
    (fun y => apply F (project hs ((Trace.pack m V).symm (Trace.pack m V x)))
      (fun i => apply G (project hs ((Trace.pack m V).symm (Trace.pack m V x)),project hw y)
        fun j => f (project hw y,i,j))) = _
  rw [Equiv.symm_apply_apply]
  exact reported hc hs hw ha x (fun b => apply F (project hs x)
    (fun i => apply G (project hs x,b) fun j => f (b,i,j)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
