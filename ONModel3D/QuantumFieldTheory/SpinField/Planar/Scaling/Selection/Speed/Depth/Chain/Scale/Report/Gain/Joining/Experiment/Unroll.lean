module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Test

/-! Unroll a fixed number of unpriced levels at any leaf, without a
Euclidean placement assumption on its spin pixels. -/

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

def rawReader (k : ℕ) (σ : SpinConfiguration 2) :=
  (a.bottom H).output H (read _ σ) (a.depth-k)

omit [Nonempty A] in
private theorem original_eq : (a.bottom H).original H a.depth = a.bottom H := by
  simp [Rows.original,bottom,Readers.rows]

theorem raw_measurable (k : ℕ) (z : Site) (x : A) :
    Measurable (fun σ => (a.rawReader H k σ z).mass x) :=
  ((a.bottom H).output_measurable H _ z x).comp (LayerBridge.Exterior.continuous_read _).measurable

theorem unroll (hk : k ≤ a.depth) (hz : z ∈ a.layout.leaf) (σ : SpinConfiguration 2) :
    (a.readout H).read σ z =
      Law.array (fun d => ((push (fun _ => H))^[k] (a.rawReader H k σ)) (child m z d)) := by
  have ht (i : ℕ) (hi : i ≤ k) :
      (a.bottom H).output H (read _ σ) (a.depth-k+i) =
        (push (fun _ => H))^[i] (a.rawReader H k σ) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',← ih (by omega)]
      funext w
      rw [← add_assoc,Rows.output]
      exact congrArg (fun P => (Law.array P).bind H)
        (funext fun d => congrArg ((a.bottom H).output H (read _ σ) (a.depth-k+i))
          (a.layout.below (by omega : a.depth-k+i < a.depth+1) w d))
  have he := ht k le_rfl
  rw [Nat.sub_add_cancel hk] at he
  change (a.base H).start H (read _ σ) z = _
  rw [Rows.start,dite_eq_left hz,← he]
  refine congrArg Law.array (funext fun d => ?_)
  have hv := ((a.bottom H).top_agrees H σ ⟨z,hz⟩ d).symm
  rw [a.original_eq,a.layout.below (Nat.lt_succ_self _)] at hv
  exact hv

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
