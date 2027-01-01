module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Separation
import Mathlib.Tactic.Linarith

/-! The factors meeting the distinguished slot act through the span of ordinary observations strictly outside the unit ball. Closed factors away from the slot contribute only scalars. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

open Network.Flow.Mark.Source (Distinct visits list replace slot)
open Speed.Depth.Radial.Magnetic.Word.Cut (Program)
variable {α β J : Type} [CommRing J] {f : α → Leg} {r : α}
    {L : Space J →ₗ[J] J}

def SeparatedWord (O : Family) : Prop := Interior O ∧ ∀ i, 1 < radius (O.2 i).center

def distant (L : Space J →ₗ[J] J) : Submodule J (Space J →ₗ[J] J) :=
  Submodule.span J (view L '' {O | SeparatedWord O})

def ClearWord (f : α → Leg) (r : α) (w : Multiset α) : Prop :=
  Distinct f w ∧ (r ∈ w → ∀ z ∈ w, z ≠ r → 1 < radius (f z).1)

theorem read_word {w : Multiset α} (h : ClearWord f r w) (hr : r ∈ w) :
    ∃ V ∈ distant L, ∀ y, L ((w.map (replace f r y)).prod) = V y := by
  obtain ⟨w,rfl⟩ := Multiset.exists_cons_of_mem hr
  obtain ⟨hn,hw⟩ := Multiset.nodup_cons.mp h.1.nodup
  have hm (z : α) (hz : z ∈ w) : z ∈ r ::ₘ w := Multiset.mem_cons.mpr (Or.inr hz)
  have hd : Distinct f w :=
    ⟨hw,fun z hz z' hz' => h.1.separate z (hm z hz) z' (hm z' hz')⟩
  have hs : SeparatedWord (list f w) := by
    refine ⟨hd.interior,fun i => ?_⟩
    have hi : w.toList.get i ∈ w := Multiset.mem_toList.mp (List.get_mem _ _)
    exact h.2 hr _ (hm _ hi) (fun e => hn (e ▸ hi))
  refine ⟨view L (list f w),Submodule.subset_span ⟨_,hs,rfl⟩,fun y => ?_⟩
  change _ = L (Mark.word J (list f w) * y)
  rw [Multiset.map_cons,Multiset.prod_cons,Source.untouched hn,Source.list_word,mul_comm,
    replace,ite_eq_left rfl]

variable (L : Space J →ₗ[J] J) (g : β → J)

def Guarded (f : α → Leg) (r : α) : Cut.Slot α β → Prop
  | .inl w => ClearWord f r w
  | .inr _ => True

theorem zero_factor {m : Multiset (Cut.Slot α β)}
    (h : (m.map (visits r)).sum = 0) (y : Space J) :
    (m.map (slot L (replace f r y) g)).prod =
      (m.map (slot L (token J ∘ f) g)).prod := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons i m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons] at h
    obtain ⟨hi,hm⟩ := Nat.add_eq_zero_iff.mp h
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,ih hm]
    cases i with
    | inr _ => rfl
    | inl w =>
      rw [Source.slot_open,Source.slot_open,Source.untouched (Multiset.count_eq_zero.mp hi)]

theorem read_product {m : Multiset (Cut.Slot α β)}
    (h : (m.map (visits r)).sum = 1) (hc : ∀ i ∈ m, Guarded f r i) :
    ∃ V ∈ distant L, ∀ y, (m.map (slot L (replace f r y) g)).prod = V y := by
  induction m using Multiset.induction_on with
  | empty => simp at h
  | cons i m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons] at h
    have hi := hc i (Multiset.mem_cons_self i m)
    by_cases he : visits r i = 0
    · obtain ⟨V,hV,hv⟩ := ih (by omega)
        (fun j hj => hc _ (Multiset.mem_cons.mpr (Or.inr hj)))
      let a := slot L (token J ∘ f) g i
      refine ⟨a • V,(distant L).smul_mem _ hV,fun y => ?_⟩
      have hh := zero_factor L g (f := f) (r := r) (m := {i}) (by simpa using he) y
      simp only [Multiset.map_singleton,Multiset.prod_singleton] at hh
      rw [Multiset.map_cons,Multiset.prod_cons,hv,hh,LinearMap.smul_apply,smul_eq_mul]
    have hm : (m.map (visits r)).sum = 0 := by omega
    cases i with
    | inr i => exact (he rfl).elim
    | inl w =>
      obtain ⟨V,hV,hv⟩ := read_word (L := L) (f := f) (r := r) (w := w) hi
        (Classical.byContradiction fun hn => he (Multiset.count_eq_zero_of_notMem hn))
      let a := (m.map (slot L (token J ∘ f) g)).prod
      refine ⟨a • V,(distant L).smul_mem _ hV,fun y => ?_⟩
      rw [Multiset.map_cons,Multiset.prod_cons,zero_factor L g hm,Source.slot_open,hv,
        LinearMap.smul_apply,smul_eq_mul,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
