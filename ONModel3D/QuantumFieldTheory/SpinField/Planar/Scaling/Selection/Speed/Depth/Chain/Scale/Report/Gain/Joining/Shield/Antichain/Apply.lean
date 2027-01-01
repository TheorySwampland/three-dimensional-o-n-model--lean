module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Freeze
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Array

/-! Compute one layer by the true array of corrected parent laws, including all unsampled parents by marginalization. Only the current stops are appended to the frozen history. -/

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

def activePositions (h : CoversLayer A j V) : ↥(layer A j) ↪ ↥V where
  toFun i := ⟨i.val.val.2,h _ i.property⟩
  inj' i l he := Subtype.ext (Subtype.ext (Prod.ext
    (((mem_filter.mp i.property).2).trans ((mem_filter.mp l.property).2).symm)
    (congrArg Subtype.val he)))

theorem waiting_step (h : CoversLayer A (j+1) Y)
    (z : ↥L.nodes → B) (x : ↥V → B) (p : ↥Y → Law B)
    (hp : ∀ i, node q K (overwrite j z x) i.val = p (activePositions h i)) :
    waiting q K ha g j z x =
      (Law.array p).mean (waiting q K ha g (j+1) (freeze A j z x)) := by
  have he (i : ↥L.nodes) (hi : i ∈ layer A (j+1)) : (chain q K L).level i = j+1 :=
    (mem_filter.mp hi).2
  have hp' : (fun i : ↥(layer A (j+1)) =>
      (chain q K L).kernel i.val () (overwrite j z x)) = p ∘ activePositions h := funext hp
  rw [waiting,later_step,eval_array _ _ _ he,hp']
  let f := later q K ha g (j+1) ∘ plug (layer A (j+1)) (overwrite j z x)
  refine ((Precision.restrict_array p (activePositions h)).mean f).symm.trans ?_
  refine congrArg _ (funext fun y => later_uses q K ha g (j+1) _ _ ?_)
  intro i hi
  obtain ⟨hi',h₁|⟨h₁,h₂⟩⟩ := mem_filter.mp hi
  · have hl : i ∈ layer A (j+1) := mem_filter.mpr ⟨hi',h₁⟩
    rw [plug,dite_eq_left hl,overwrite,dite_eq_left (And.intro h₁ (h _ hl))]
    rfl
  have hn : i ∉ layer A (j+1) := fun h => h₁.ne (mem_filter.mp h).2
  rw [plug_outside _ hn]
  symm
  rw [overwrite,dite_eq_right (fun he => h₁.ne he.1),freeze,ite_eq_left h₂]

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
