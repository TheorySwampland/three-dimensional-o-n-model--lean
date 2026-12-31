module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Transfer
import Mathlib.Tactic.Choose

/-! Read the selected positions by their previous names. The test can
still be any bounded function of the stopped letters together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Window

variable {m n : ℕ} {L R : Experiment.Layout m} {B U : Type}
    {h : Experiment.Extends L R n} {S : Finset R.Index}

private theorem selected_mem (h : Experiment.Extends L R n) (S : Finset R.Index) (z : ↥L.nodes)
    (hz : place h z ∈ S) : z ∈ select h S := mem_filter.mpr ⟨mem_univ _,hz⟩

attribute [local instance 2000] indexDecidable stopDecidable

def chosen (h : Experiment.Extends L R n) (S : Finset R.Index) : Finset L.Index :=
  (select h S).image Sum.inr

theorem transfer_test [Nonempty U] (h : Experiment.Extends L R n)
    (hs : ∀ x ∈ S, ∃ z, place h z = x) (b : U → B)
    {f : (↥S → B) → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    ∃ g : (↥(chosen h S) → B) → ℝ, (∀ x, g x ∈ Set.Icc 0 1) ∧
      ∀ x : R.State B U, f (stopped S b x) =
        g (stopped (chosen h S) b (h.project b x)) := by
  choose z hz using fun i : ↥S => hs i i.property
  have hm (i : ↥S) : (Sum.inr (z i) : L.Index) ∈ chosen h S :=
    mem_image.mpr ⟨z i,selected_mem h S _ (by rw [hz]; exact i.property),rfl⟩
  refine ⟨fun y => f (fun i => y ⟨_,hm i⟩),fun _ => hf _,fun x => congrArg f ?_⟩
  funext i
  change extract b x i.val = extract b x (place h (z i))
  rw [hz]

theorem only_nodes (h : Experiment.Extends L R n) (S : Finset R.Index) (x : L.Index)
    (hx : x ∈ chosen h S) : ∃ z : ↥L.nodes, x = .inr z := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact ⟨i,rfl⟩

end Physical.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
