module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Apply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Forest

/-! On a complete rectangle the parent kernel receives its original word of child letters. The formula works for either all parents or just the live parents. -/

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

open Recovery.Layer.Band.Tree (child)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)

def rowAt (K : Rules B m) (j : ℕ) (h : ∀ i : ↥Y, ∀ d, child m i.val d ∈ V)
    (x : ↥V → B) (i : ↥Y) :=
  K j i.val (fun d => x ⟨child m i.val d,h i d⟩)

theorem waiting_next (h : CoversLayer A (j+1) Y)
    (hr : ∀ y, L.Regular (j+1) y) (hc : ∀ i : ↥Y, ∀ d, child m i.val d ∈ V)
    (z : ↥L.nodes → B) (x : ↥V → B) :
    waiting q K ha g j z x =
      (Law.array (rowAt K j hc x)).mean (waiting q K ha g (j+1) (freeze A j z x)) := by
  refine waiting_step q K ha g h z x _ ?_
  rintro ⟨⟨⟨n,y⟩,hy⟩,hi⟩
  have he : n = j+1 := (mem_filter.mp hi).2
  subst n
  refine congrArg (K j y) (funext fun d => ?_)
  have hm : L.down j y d ∈ V := by
    rw [hr y j rfl d]
    exact hc (activePositions h ⟨⟨(j+1,y),hy⟩,hi⟩) d
  rw [successor,overwrite,dite_eq_left (And.intro rfl hm)]
  exact congrArg x (Subtype.ext (hr y j rfl d))

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
