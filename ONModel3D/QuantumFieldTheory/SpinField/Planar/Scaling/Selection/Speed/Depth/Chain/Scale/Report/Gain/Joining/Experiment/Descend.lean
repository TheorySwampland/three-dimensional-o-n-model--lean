module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Lowest

/-! A reading partway down the tree can be recomputed by starting at the
raw pixels and applying only the remaining original kernels. -/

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

namespace Sample

variable (a : Sample A m) (H : Word A m → Law A)

theorem raw_levels (k : ℕ) (σ : SpinConfiguration 2) :
    a.rawReader H k σ =
      (push (fun _ => H))^[a.depth-k+1] (a.lowest H σ) := by
  have he (j : ℕ) (hj : j ≤ a.depth) :
      (a.bottom H).output H (read _ σ) j =
        (push (fun _ => H))^[j+1] (a.lowest H σ) := by
    induction j with
    | zero =>
      have hz := a.raw_zero H σ
      rw [rawReader,Nat.sub_self] at hz
      exact hz
    | succ i ih =>
      rw [Function.iterate_succ_apply',← ih (by omega)]
      funext z
      rw [Rows.output]
      exact congrArg (fun P => (Law.array P).bind H)
        (funext fun d => congrArg ((a.bottom H).output H (read _ σ) i)
          (a.layout.below (by omega : i < a.depth+1) z d))
  exact he _ (Nat.sub_le _ _)

theorem raw_steps (hk : k+1 ≤ a.depth) (σ : SpinConfiguration 2) :
    a.rawReader H (k+1) σ =
      (push (fun _ => H))^[a.depth-k] (a.lowest H σ) := by
  rw [a.raw_levels H (k+1),show a.depth-(k+1)+1 = a.depth-k by omega]

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
