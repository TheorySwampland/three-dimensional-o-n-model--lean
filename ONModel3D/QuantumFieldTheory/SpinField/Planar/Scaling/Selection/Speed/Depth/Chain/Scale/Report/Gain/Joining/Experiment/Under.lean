module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Addresses
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Descend

/-! Specify the restart reader only under a chosen ancestor. The remaining
sites of the layout may use completely different measurements. -/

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

open Translation.Placement (ancestor ancestor_child)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open Recovery.Layer.Band.Tree (offset)

namespace Sample

variable (a : Sample A m) (H : Word A m → Law A) {h : ℕ}

theorem raw_prescribed (hk : h+1 ≤ a.depth) (σ : SpinConfiguration 2)
    (P : Site → Law A) (d : ↥(box m))
    (he : ∀ i, ancestor m (a.depth+2) i = ancestor m (h+1) z → a.lowest H σ i = P i) :
    a.rawReader H (h+1) σ (child m z d) =
      ((push (fun _ => H))^[a.depth-h] P) (child m z d) := by
  rw [a.raw_steps H hk]
  exact Reading.propagate H (fun _ hi => he _ (Reading.ancestor_at hk hi))

theorem lowest_under (hw : ancestor m (a.depth+2) z ∈ a.layout.leaf)
    (σ : SpinConfiguration 2) :
    ∃ hz : index 0 m z ∈ (a.layout.grow (a.depth+1)).leaf,
      a.lowest H σ z = a.readers.law (⟨_,hz⟩,offset m z) σ := by
  have hz := (Reading.grown a.layout (a.depth+1) (index 0 m z)).mpr hw
  exact ⟨hz,dite_eq_left hz⟩

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
