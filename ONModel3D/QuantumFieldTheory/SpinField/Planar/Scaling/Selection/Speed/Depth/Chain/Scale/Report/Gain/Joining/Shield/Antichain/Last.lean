module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Chart

/-! At the requested generation the remaining reading is exactly the original test on its specified sites. No private parent above it is sampled. -/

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

def testAt (g : (↥S → B) → ℝ) (w : ↥(single h) → B) :=
  g (fun z => w ⟨stamp h z,stamp_mem h z⟩)

theorem testAt_bound {g : (↥S → B) → ℝ} (hg : ∀ x, |g x| ≤ 1) (w : ↥(single h) → B) :
    |testAt h g w| ≤ 1 := hg _

variable [Fintype B] (q : Law B) (K : Rules B m) (g : (↥S → B) → ℝ)

theorem last_at (hs : S ⊆ box N) (z : ↥L.nodes → B) (x : Word B N) :
    waiting q K (single_node h) (testAt h g) i z x = Precision.inside hs g x := by
  rw [waiting,later_end q K _ _ i (single_height h)]
  unfold testAt Precision.inside
  apply congrArg g
  funext y
  let p : ↥(single h) := ⟨stamp h y,stamp_mem h y⟩
  have he : (single_node h p.val p.property).choose =
      (⟨(i,y.val),h _ y.property⟩ : ↥L.nodes) :=
    Sum.inr.inj (single_node h p.val p.property).choose_spec.symm
  change overwrite i z x (single_node h p.val p.property).choose = _
  rw [he,overwrite,dite_eq_left (And.intro rfl (hs y.property))]

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
