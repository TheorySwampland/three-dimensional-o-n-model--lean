module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Private

/-! Read the two private kernels on the packed table by indexing each fine site at its unique parent. -/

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

def unpack (hs : S ⊆ Block.region 0 m V) (x : Trace.Pattern (Word A m) V) :=
  project hs ((Trace.pack m V).symm x)

omit [Fintype A] in
theorem local_pair (hs : S ⊆ Block.region 0 m V) (hn : S ⊆ box N)
    (hf : Sides m a h F G) :
    Local a.core (F.along (unpack hs)).mass ∧
      ∀ b, Local (box N \ a.rim h)
        (fun x => (G.along (Prod.map (unpack hs) id)).mass (x,b)) := by
  constructor
  · intro x y he
    refine hf.inside _ _ fun i hi => ?_
    let j : ↥(Block.region 0 m V) := ⟨i.val,hs i.property⟩
    exact congrFun (he ((Trace.address m V).symm j).1 hi) ((Trace.address m V).symm j).2
  intro b x y he
  refine hf.outside _ _ b fun i hi => ?_
  let j : ↥(Block.region 0 m V) := ⟨i.val,hs i.property⟩
  exact congrFun (he ((Trace.address m V).symm j).1 (mem_sdiff.mpr ⟨parents hn m i,hi⟩))
    ((Trace.address m V).symm j).2

omit [Fintype A] in
theorem visible {Y : Type} {f : Trace.Pattern A V → Y} (hw : W ⊆ V)
    (hlocal : Local W f) :
    Radial.Magnetic.Word.Cross.Reads (project hw) f := by
  intro x y he
  exact hlocal x y fun i hi => congrFun he ⟨i.val,hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
