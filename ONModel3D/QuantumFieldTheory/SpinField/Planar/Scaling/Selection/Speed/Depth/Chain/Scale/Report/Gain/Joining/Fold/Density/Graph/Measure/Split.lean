module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Length

/-! Enumerate a nodup word by its actual occurrences and split its multiset image without discarding the order-independent multiplicities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Finset
open scoped Classical

theorem enumerate {I : Type} (s : Finset I) :
    (univ : Finset (↥s)).val.map Subtype.val = s.val := by
  let e : ↥s ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  have h : univ.map e = s := by
    ext i
    rw [map_eq_image,mem_image]
    exact ⟨fun ⟨a,_,ha⟩ => ha ▸ a.property,fun hi => ⟨⟨i,hi⟩,mem_univ _,rfl⟩⟩
  exact congrArg Finset.val h

theorem partition {I J : Type} (s : Finset I) (p : I → Prop) (f : I → J) :
    s.val.map f = (s.filter p).val.map f + (s.filter fun x => ¬ p x).val.map f := by
  have hd : Disjoint (s.filter p) (s.filter fun x => ¬ p x) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_filter.mp h₂).2 (mem_filter.mp h₁).2
  have he : (s.filter p).disjUnion (s.filter fun x => ¬ p x) hd = s := by
    ext i
    rw [mem_disjUnion,mem_filter,mem_filter]
    tauto
  rw [← Multiset.map_add]
  exact congrArg (Multiset.map f) (congrArg Finset.val he.symm)

theorem split_count {I : Type} (s : Finset I) (p : I → Prop) :
    s.card = (s.filter p).card + (s.filter fun x => ¬ p x).card := by
  have h := congrArg Multiset.card (partition s p id)
  simpa only [Multiset.card_add,Multiset.card_map,← Finset.card_def] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
