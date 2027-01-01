module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Last
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Merged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Cylinder.Fixed

/-! Testing one generation by the stopped experiment reproduces the finite corrected cylinder exactly. The input may be any extension of the same microscopic word. -/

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

variable {i j N : ℕ} {S V : Finset Site} (h : ∀ z ∈ S, (i,z) ∈ L.nodes)

variable [Fintype B] (q : Law B) (K : Rules B m)
    (g : (↥S → B) → ℝ) (hs : S ⊆ box N)

theorem fixed_read (hr : ∀ j y, L.Regular j y) (z : ↥L.nodes → B) (w : Site → B) :
    waiting q K (single_node h) (testAt h g) 0 z (L.leaf.restrict w) =
      Precision.Circuit.Cylinder.read K (Precision.inside hs g) i ((box (Precision.window m N i)).restrict w) := by
  cases i with
  | zero =>
    rw [waiting_restrict q K (single_node h) (testAt h g) (first_layer _) (single_covers h hs)]
    exact last_at h q K g hs z _
  | succ k =>
    rw [waiting_merged q K (single_node h) (testAt h g) (single_covers h hs) hr
      (fun j hj => single_other h (Nat.lt_succ_of_le hj).ne) z w]
    exact congrArg _ (funext fun x => last_at h q K g hs z x)

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
