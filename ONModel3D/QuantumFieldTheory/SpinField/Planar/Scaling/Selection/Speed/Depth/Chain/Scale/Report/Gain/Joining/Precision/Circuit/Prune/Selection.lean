module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Division
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Slots

/-! Extend the set of charged variables by the new activities and ordinary inputs only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset
open Roster (Words)
open scoped Classical

variable {ι C : Type} {X T R : Finset Site} (h : Division X T R)
    (E : Finset (Finset Site))
set_option maxHeartbeats 700000

def Division.merge (c : Words C T) (e : Words C R) : Words C X :=
  (h.pair C).symm (c,e)

theorem Division.merge_left (c : Words C T) (e : Words C R) (i : ↥T) :
    h.merge c e ⟨i.val,h.left i.property⟩ = c i :=
  congrFun (congrArg Prod.fst ((h.pair C).apply_symm_apply (c,e))) i

theorem Division.merge_right (c : Words C T) (e : Words C R) (i : ↥R) :
    h.merge c e ⟨i.val,h.right i.property⟩ = e i :=
  congrFun (congrArg Prod.snd ((h.pair C).apply_symm_apply (c,e))) i

def Division.fixedIndex (ι : Type) (i : ↥T) : Slots ι E X :=
  .inr (.inr ⟨i.val,h.left i.property⟩)

def Division.freeIndex (ι : Type) (i : ↥R) : Slots ι E X :=
  .inr (.inr ⟨i.val,h.right i.property⟩)

theorem Division.fixed_injective : Function.Injective (h.fixedIndex E ι) :=
  fun _ _ e => Subtype.ext (congrArg (fun j : ↥X => j.val) (Sum.inr.inj (Sum.inr.inj e)))

theorem Division.free_injective : Function.Injective (h.freeIndex E ι) :=
  fun _ _ e => Subtype.ext (congrArg (fun j : ↥X => j.val) (Sum.inr.inj (Sum.inr.inj e)))

variable [Fintype ι] [DecidableEq ι] (G : Finset ι)

def Division.charged : Finset (Slots ι E X) :=
  ((Gᶜ).image Sum.inl ∪ groups ι E X) ∪ univ.image (h.fixedIndex E ι)

theorem Division.charged_old (i : ι) :
    Sum.inl i ∈ h.charged E G ↔ i ∉ G := by
  simp [charged,groups,fixedIndex]

theorem Division.charged_group (i : Fin E.card) :
    Sum.inr (.inl i) ∈ h.charged E G :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))

theorem Division.charged_letter (i : ↥X) :
    Sum.inr (.inr i) ∈ h.charged E G ↔ i.val ∈ T := by
  simp [charged,groups,fixedIndex]
  exact ⟨fun ⟨j,hj,he⟩ => (congrArg Subtype.val he : j = i.val) ▸ hj,
    fun hi => ⟨i.val,hi,Subtype.ext rfl⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
