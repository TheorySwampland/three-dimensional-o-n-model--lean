module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Place

/-! The angular reading window changes with the restart scale.
Keep the site names of the short tree independent of this choice
and vary only its measurable input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Window

variable {m n j k : ℕ}

def region (L : Experiment.Layout m) (Λ : Finset Site) : Experiment.Layout m :=
  { L with region := Λ }

theorem region_grow (L : Experiment.Layout m) (Λ : Finset Site) (j : ℕ) :
    (region L Λ).grow j = region (L.grow j) Λ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Experiment.Layout.grow,ih]; rfl

theorem separate (L : Experiment.Layout m) (Λ : Finset Site) (hl : L.Separate) :
    (region L Λ).Separate := hl

theorem covers (L : Experiment.Layout m) (Λ : Finset Site) (hk : n+1+j = k) :
    Experiment.Extends (region (L.grow (j+1)) Λ) ((region L Λ).grow (k+1)) n := by
  rw [← region_grow]
  exact steps _ hk

theorem named (L : Experiment.Layout m) (Λ : Finset Site)
    (hk : n+1+j = k) {S : Finset ((region L Λ).grow (k+1)).Index}
    (hs : ∀ x ∈ S, k+1 ≤ ((region L Λ).grow (k+1)).level x + j) :
    ∀ x ∈ S, ∃ z, place (covers L Λ hk) z = x := by
  intro x hx
  have he := selected (L := region L Λ) (A := S) hk (fun y hy => by have := hs y hy; omega)
  have hm : x ∈ (select (steps (region L Λ) hk) S).image (place (steps (region L Λ) hk)) :=
    he.ge hx
  obtain ⟨z,_,hz⟩ := mem_image.mp hm
  have ha : z.val ∈ (region (L.grow (j+1)) Λ).nodes := by
    rw [← region_grow]
    exact z.property
  exact ⟨⟨z.val,ha⟩,hz⟩

end Physical.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
