module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top.Bonds

/-! The ordinary and spherical copies differ only by their magnetic
leg units. A common translation, dilation or added marked chain
preserves this relation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Finset Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell Space)
open MarkStep.Top (Bonds)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F}
    {δ K u s τ : ℝ} {ρ t : Spacing} {w y : Flow.Family} {n m b : ℕ}

open Letter.Period.Magnetic.Placement (center_shift marks_shift first_shift)

theorem same (w : Flow.Family) : Bonds w w :=
  ⟨w.2,rfl,fun _ => ⟨rfl,rfl,rfl,le_rfl,fun _ => rfl⟩⟩

theorem length (h : Bonds w y) : w.1 = y.1 := by
  obtain ⟨_,rfl,_⟩ := h
  rfl

theorem translated (h : Bonds w y) (z : Point 2) :
    Bonds (Placement.translate z w) (Placement.translate z y) := by
  have hp (x : Item) : (Placement.shift z x).pin.2.2 = x.pin.2.2 := by cases x <;> rfl
  obtain ⟨f,rfl,hf⟩ := h
  refine ⟨Placement.shift z ∘ f,rfl,fun i => ?_⟩
  change Fin w.1 at i
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hf i
  simp only [Placement.translate,Function.comp_apply,center_shift,marks_shift,first_shift,hp,h₁,h₂,h₃,true_and]
  exact ⟨h₄,h₅⟩

theorem shrunk (h : Bonds w y) (a : Spacing) :
    Bonds (Slot.shrinkBy a w) (Slot.shrinkBy a y) := by
  have hp (x : Item) : (x.scale a).pin.2.2 = x.pin.2.2 := by cases x <;> rfl
  obtain ⟨f,rfl,hf⟩ := h
  refine ⟨Item.scale a ∘ f,rfl,fun i => ?_⟩
  change Fin w.1 at i
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hf i
  simp only [Slot.shrinkBy,Function.comp_apply,Item.center_scale,Item.marks_scale,
    Item.first_scale,hp,h₁,h₂,h₃,true_and]
  exact ⟨mul_le_mul_of_nonneg_left h₄ a.property.le,fun hi => congrArg (a.val * ·) (h₅ hi)⟩

theorem prepend_common (h : Bonds w y) (v : Flow.Family) : Bonds (Flow.join v w) (Flow.join v y) := by
  obtain ⟨f,rfl,hf⟩ := h
  refine ⟨Fin.append v.2 f,rfl,fun i => ?_⟩
  change Fin (v.1+w.1) at i
  cases i using Fin.addCases with
  | left i =>
    simp [Flow.join]
  | right i => simpa only [Flow.join,Fin.append_right] using hf i

theorem arm (h : Bonds w y) (F : Frame κ) (j : ℕ) :
    Bonds (Slot.arm F j w) (Slot.arm F j y) :=
  prepend_common (shrunk h _) _

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
