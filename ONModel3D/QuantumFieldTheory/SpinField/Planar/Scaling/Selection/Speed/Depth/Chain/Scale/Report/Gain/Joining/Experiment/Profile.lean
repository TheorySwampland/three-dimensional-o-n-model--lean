module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Sample

/-! Specify the raw and grouped readings from a common accepted window.
The spatial coordinates and sensor state are retained at the cut. -/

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

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : Tier.Route A (Word A m)} {κ η : ℝ} {u : ι → Sample A m}
    {K : ι → ℕ → Site → Word A m → Law A}

structure Profile (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : Tier.Route A (Word A m))
    (κ η : ℝ) (k : ℕ) where
  scale : ℕ
  sensor : Sensor A 0 scale
  origin : Letters A
  height : ℕ
  depth : k < height
  chain : ValidRun ν r κ η height origin sensor
  law : Letters A
  reported : Reported ν law (Recovery.Layer.Band.Tree.iterate
    (fun _ => r.kernel) sensor k).output κ η

namespace Profile

variable (y : ∀ j, Profile ν r κ η (u j).depth)

def Central (l : Filter ι) : Prop :=
  ∀ n, ∀ᶠ j in l, ∀ z ∈ box (reach m ((u j).depth+1) n),
    (u j).readers.Agrees (y j).sensor z

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
