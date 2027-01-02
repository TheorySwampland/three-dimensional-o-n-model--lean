module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Row

/-! Keep the previous sites together with the new stops, but freeze only actual stops. The other letters remain available to the parent stencil. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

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
open Precision.Circuit.Roster (Words lawsAt)
open Calibration.Parent (address)
variable {Z : Finset Site}

open Precision.Circuit.Roster (pull)

omit [Fintype B] in
include ht hr in
theorem register_in (hj : j ≤ N) (hV : V ⊆ boxes m N k j) :
    V ∪ Stop.sites S j ⊆ boxes m N k j :=
  union_subset hV (levels_in ht hr hj).stops

include ht hr in
theorem forward_box (pad : B) (hj : j < N) (hV : V ⊆ boxes m N k j)
    (z : ↥(charts T R n).nodes → B) (x : Words B (boxes m N k j)) :
    waiting q K hS f j z x =
      (Law.array (lawsAt (A := boxes m N k (j+1)) pad (K j) x)).mean
        (onward q K hS f (show Stop.sites S j ⊆ V ∪ Stop.sites S j from subset_union_right) z
          (pull (register_in ht hr hj.le hV) x)) :=
  forward q K hS f pad subset_union_right (register_in ht hr hj.le hV)
    (levels_in ht hr hj) (Experiment.Layout.regular_forest _) (daughter_mem hj) z x

include ht hr in
theorem onward_box (hZ : Stop.sites S j ⊆ Z) (hj : j < N) (hV : Z ⊆ boxes m N k j)
    (z : ↥(charts T R n).nodes → B) (x : Words B (boxes m N k j))
    (y : Words B (boxes m N k (j+1))) :
    onward q K hS f hZ z (pull hV x) y =
      waiting q K hS f (j+1) (freeze S j z x) y := by
  have h₀ : pull hZ (pull hV x) = x ∘ stopInclude (levels_in (S := S) ht hr hj.le) := rfl
  rw [onward,captureWord,h₀,freeze_at]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
