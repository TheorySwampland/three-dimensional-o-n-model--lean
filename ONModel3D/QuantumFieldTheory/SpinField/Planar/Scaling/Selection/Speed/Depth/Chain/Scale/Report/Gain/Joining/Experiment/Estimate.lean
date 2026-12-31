module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Propagation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Deviation

/-! For an arbitrary external chart, compare the full input probability
with the same number of steps of a prescribed reference reader. -/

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

open Reading (tip spread push_gap)

namespace Sample

variable (a : Sample A m) (H : Word A m → Law A)

theorem estimate (hk : k ≤ a.depth) (hz : z ∈ a.layout.leaf) (σ : SpinConfiguration 2)
    (P : Site → Law A) (x : Word A m) :
    |((a.readout H).read σ z).mass x -
      (Law.array (fun d => ((push (fun _ => H))^[k] P) (child m z d))).mass x| ≤
      (Fintype.card (Word A m):ℝ)^k * ∑ d, spread m k (a.rawReader H k σ) P (child m z d) := by
  rw [a.unroll H hk hz,mul_sum]
  refine (Reading.telescope univ (f := fun d =>
      (((push (fun _ => H))^[k] (a.rawReader H k σ)) (child m z d)).mass (x d))
    (g := fun d => (((push (fun _ => H))^[k] P) (child m z d)).mass (x d))
    (fun i => ?_) (fun i => ?_)).trans (sum_le_sum fun d _ => push_gap H _ _ k _ (x d))
  all_goals rw [abs_of_pos (Law.positive ..)]; exact Law.le_one _ _

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
