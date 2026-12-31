module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Unroll

/-! At the last restart, open the entire sensor array into the actual raw
pixel law. The value chosen at absent addresses is never read by a leaf. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ} {ι : Type}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ι}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

open Recovery.Layer.Band.Tree (child push)
variable {z : Site}

open Recovery.Layer.Band.Tree (offset child_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
namespace Sample

variable (a : Sample A m) (H : Word A m → Law A)

def lowest (σ : SpinConfiguration 2) (i : Site) :=
  if hi : index 0 m i ∈ (a.layout.grow (a.depth+1)).leaf then
    a.readers.law (⟨_,hi⟩,offset m i) σ
  else H Classical.ofNonempty

theorem lowest_child (σ : SpinConfiguration 2) (i : Site) (d : ↥(box m)) :
    a.lowest H σ (child m i d) =
      if hi : i ∈ (a.layout.grow (a.depth+1)).leaf then a.readers.law (⟨i,hi⟩,d) σ
      else H Classical.ofNonempty := by
  have he := mem_tile.mp (child_mem m i d)
  have hd : offset m (child m i d) = d := by
    apply Subtype.ext
    change child m i d - width m • index 0 m (child m i d) = d.val
    rw [he,child,add_sub_cancel_left]
  rw [lowest,he,hd]

theorem raw_zero (σ : SpinConfiguration 2) :
    a.rawReader H a.depth σ = push (fun _ => H) (a.lowest H σ) := by
  funext i
  rw [rawReader,Nat.sub_self,Rows.output,push]
  refine congrArg (fun q : Law (Word A m) => q.bind H) ?_
  by_cases hi : i ∈ (a.layout.grow (a.depth+1)).leaf
  · rw [Rows.start,dite_eq_left hi]
    refine congrArg Law.array (funext fun d => ?_)
    rw [a.lowest_child,dite_eq_left hi]
    exact a.readers.exact_read _ _ _ d σ
  rw [Rows.start,dite_eq_right hi]
  refine congrArg Law.array (funext fun d => ?_)
  rw [a.lowest_child,dite_eq_right hi]

theorem unroll_all (hz : z ∈ a.layout.leaf) (σ : SpinConfiguration 2) :
    (a.readout H).read σ z =
      Law.array (fun d => ((push (fun _ => H))^[a.depth+1] (a.lowest H σ)) (child m z d)) := by
  simp only [a.unroll H (le_refl a.depth) hz,a.raw_zero,Function.iterate_succ_apply]

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
