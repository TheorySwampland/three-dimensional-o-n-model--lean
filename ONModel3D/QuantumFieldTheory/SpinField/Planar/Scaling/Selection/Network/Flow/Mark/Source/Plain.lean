module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Observation

/-! Number a multiset of separated letters as an ordinary word. Deleting its distinguished central letter leaves an exterior word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source

open Finset
open Speed.Depth.Radial.Magnetic.Word.Cut (Program Wall)
open Speed.Depth.Radial.Magnetic.Word
open scoped Classical

variable {α β J : Type} [CommRing J] {L : Space J →ₗ[J] J}
    {f : α → Leg} {w : Multiset α} {t : α}

def list (f : α → Leg) (w : Multiset α) : Family :=
  ⟨w.toList.length,fun i => .inl (f (w.toList.get i))⟩

theorem list_plain (f : α → Leg) (w : Multiset α) : Plain (list f w) := fun _ => rfl

theorem list_word (J : Type) [CommRing J] (f : α → Leg) (w : Multiset α) :
    Mark.word J (list f w) = (w.map (token J ∘ f)).prod := by
  change (∏ i : Fin w.toList.length, (token J ∘ f) w.toList[i.val]) = _
  rw [Fin.prod_univ_fun_getElem]
  exact congrArg (fun z : Multiset α => (z.map (token J ∘ f)).prod) (Multiset.coe_toList w)

structure Distinct (f : α → Leg) (w : Multiset α) : Prop where
  nodup : w.Nodup
  separate : ∀ u ∈ w, ∀ v ∈ w, (f u).1 = (f v).1 → u = v

theorem Distinct.interior (h : Distinct f w) : Interior (list f w) := by
  have hn : w.toList.Nodup := by
    rw [← Multiset.coe_nodup,Multiset.coe_toList]
    exact h.nodup
  have hm (i : Fin w.toList.length) : w.toList.get i ∈ w :=
    Multiset.mem_toList.mp (List.get_mem _ _)
  exact ⟨list_plain _ _,fun i j he => hn.injective_get
    (h.separate _ (hm i) _ (hm j) he)⟩

theorem Distinct.inside (h : Distinct f w) (J : Type) [CommRing J] :
    (w.map (token J ∘ f)).prod ∈ Mark.inside J := by
  rw [← list_word]
  exact Submodule.subset_span ⟨_,h.interior,rfl⟩

theorem Distinct.exterior (h : Distinct f (t ::ₘ w)) (ht : (f t).1 = 0) :
    Exterior (list f w) := by
  obtain ⟨htw,hn⟩ := Multiset.nodup_cons.mp h.nodup
  have hm (u : α) (hu : u ∈ w) : u ∈ t ::ₘ w := Multiset.mem_cons.mpr (Or.inr hu)
  have hw : Distinct f w :=
    ⟨hn,fun u hu v hv => h.separate u (hm u hu) v (hm v hv)⟩
  refine ⟨hw.interior.1,hw.interior.2,fun i hi => ?_⟩
  have hu : w.toList.get i ∈ w := Multiset.mem_toList.mp (List.get_mem _ _)
  have he : t = w.toList.get i := h.separate _ (Multiset.mem_cons_self _ _) _ (hm _ hu) (ht.trans hi.symm)
  exact htw (he.symm ▸ hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source
end
