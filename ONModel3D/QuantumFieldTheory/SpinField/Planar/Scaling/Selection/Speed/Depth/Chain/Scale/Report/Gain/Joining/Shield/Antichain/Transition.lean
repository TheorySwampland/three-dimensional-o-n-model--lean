module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Pending

/-! On the actual rectangular tower the stopped function advances using exactly the laws of the experiment. At the last level no auxiliary word remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

variable [Fintype B] (q : Law B) (K : Rules B m) (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (g : (↥A → B) → ℝ)

variable {j : ℕ} {V Y : Finset Site}

open Precision.Circuit (boxes child_mem_iff)
open Experiment.Layout (upper mem_upper forest mem_tiers)
open Recovery.Layer.Band.Tree (child child_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open Translation (Tilt)
variable {n N k R : ℕ} [MeasurableSpace B] {T : Tilt (Word B m)}

variable {S : Finset (charts T R n).Index}
    (hS : ∀ x ∈ S, ∃ i, x = Sum.inr i) (f : (↥S → B) → ℝ)
    (ht : T.zone = box R) (hr : R = Experiment.reach m N k)

theorem box_transition (hj : j < N) (z : ↥(charts T R n).nodes → B) (x : ↥(boxes m N k j) → B) :
    waiting q K hS f j z x =
      (Law.array (rowAt K j (daughter_mem hj) x)).mean
        (awaiting q K hS f j z (x ∘ stopInclude (levels_in ht hr hj.le))) :=
  advance q K hS f (levels_in ht hr hj.le) (levels_in ht hr hj)
    (Experiment.Layout.regular_forest _) (daughter_mem hj) z x

theorem box_end (hj : n ≤ j) (z : ↥(charts T R n).nodes → B) (x : ↥V → B) :
    waiting q K hS f j z x = f (stops S hS (overwrite j z x)) :=
  later_end q K hS f j (fun i hi => (levels_bound S i hi).trans hj) _

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
