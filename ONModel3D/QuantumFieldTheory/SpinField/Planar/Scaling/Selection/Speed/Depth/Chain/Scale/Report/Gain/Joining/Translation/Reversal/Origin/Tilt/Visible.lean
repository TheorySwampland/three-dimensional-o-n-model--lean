module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Source

/-! The physical chart is indexed by positions in the displayed volume. Passing between these indices and the switched sites preserves both the support size and the alternating signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask

open Finset
open scoped Classical

variable {V X Y : Finset Site}

def sites (Y : Finset (↥V)) := Y.image Subtype.val

theorem mem_visible (i : ↥V) : i ∈ visible V X ↔ i.val ∈ X := by
  simp [visible]

theorem visible_mono (V : Finset Site) (h : Y ⊆ X) : visible V Y ⊆ visible V X :=
  fun _ hi => (mem_visible _).mpr (h ((mem_visible _).mp hi))

theorem sites_mono {U W : Finset (↥V)} (h : U ⊆ W) : sites U ⊆ sites W :=
  image_mono Subtype.val h

theorem sites_visible (h : X ⊆ V) : sites (visible V X) = X := by
  ext i
  rw [sites,mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact (mem_visible _).mp hj
  intro hi
  exact ⟨⟨i,h hi⟩,(mem_visible _).mpr hi,rfl⟩

theorem visible_sites (U : Finset (↥V)) : visible V (sites U) = U := by
  ext i
  rw [mem_visible,sites,mem_image]
  constructor
  · rintro ⟨j,hj,he⟩
    rwa [← Subtype.ext he]
  exact fun hi => ⟨i,hi,rfl⟩

theorem visible_card (h : X ⊆ V) : (visible V X).card = X.card := by
  have he := congrArg card (sites_visible h)
  rwa [sites,card_image_of_injective _ Subtype.val_injective] at he

theorem visible_count (h : X ⊆ V) (Y : Finset Site) :
    (visible V X \ visible V Y).card = (X \ Y).card := by
  have he : visible V X \ visible V Y = visible V (X \ Y) := by
    ext
    simp only [mem_visible,mem_sdiff]
  rw [he,visible_card (sdiff_subset.trans h)]

theorem visible_part (V X Y : Finset Site) :
    visible V (V \ X ∪ Y) = (visible V X)ᶜ ∪ visible V Y := by
  ext i
  simp only [mem_visible,mem_union,mem_sdiff,mem_compl,i.property,true_and]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end
