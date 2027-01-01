module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Pending
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Word

/-! The actual cylinder used to approximate a limiting channel and the stopped experiment have an identical test inside the physical valuation. -/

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

open Precision.Chart (pull)
variable [Nonempty B] {R : ℕ}

omit [Fintype B] [Nonempty B] in
theorem at_zero (hi : Stationary.Interior A R) : CoversLayer A 0 (box R) := by
  rintro ⟨⟨j,y⟩,hy⟩ hh
  have he : j = 0 := (mem_filter.mp hh).2
  subst j
  exact hi ⟨y,(L.base y).mp hy⟩ (mem_filter.mp hh).1

include q in
theorem central_fixed (hr : ∀ j y, L.Regular j y)
    (hi : Stationary.Interior (single h) R)
    (hv : box (Precision.window m N i) ⊆ box R) :
    central K (single_node h) (testAt h g) =
      pull hv (Precision.Circuit.Cylinder.read K (Precision.inside hs g) i) := by
  funext x
  let w : Site → B := fun y => if hy : y ∈ box R then x ⟨y,hy⟩ else Classical.ofNonempty
  let z : ↥L.nodes → B := fun _ => Classical.ofNonempty
  have hh : (box R).restrict w = x := funext fun y => dite_eq_left y.property
  rw [waiting_initial q K (single_node h) (testAt h g) hi z,← hh,
    waiting_restrict q K (single_node h) (testAt h g) (at_zero hi) (first_layer _) z w]
  exact fixed_read h q K g hs hr z w

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
