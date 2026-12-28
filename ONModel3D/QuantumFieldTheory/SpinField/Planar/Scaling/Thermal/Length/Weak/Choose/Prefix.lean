module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Front
import Mathlib.Data.List.Induction

/-! A prefix selection rule for translated windows. Each window
is charged at most once. The step at which the threshold is reached
is included in full, even when several windows are entered together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open NonGaussian NonGaussian.Bridge
open scoped Classical

namespace Choose

variable {I α : Type} (Z : Finset α) (f : α → ℝ) (A : α → I → Prop) (Q : ℝ)

def seen (w : List I) : Finset α :=
  Z.filter fun z => ∃ y ∈ w, A z y

def total (w : List I) : ℝ := ∑ z ∈ seen Z A w, f z

def eligible (z : α) (w : List I) : Prop :=
  ∃ p : Entry (A z), ∃ v, w = p.word v ∧ total Z f A p.val.1 < Q

def picked (w : List I) : Finset α := Z.filter fun z => eligible Z f A Q z w

def useful (B : α → I → Prop) (w : List I) : Finset α :=
  (picked Z f A Q w).filter fun z => ∃ y ∈ w, B z y

variable {Z f A Q} {x : I} {w v u : List I}

private theorem shorter (hw : w <+: u) (hv : v <+: u) (h : w.length ≤ v.length) :
    w <+: v := by
  rcases List.prefix_or_prefix_of_prefix hw hv with he|he
  · exact he
  · rw [he.eq_of_length_le h]

theorem seen_mono (h : w <+: v) : seen Z A w ⊆ seen Z A v := by
  intro z hz
  obtain ⟨hz',i,hi,he⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hz',i,h.subset hi,he⟩

theorem total_mono (hf : ∀ z, 0 ≤ f z) (h : w <+: v) : total Z f A w ≤ total Z f A v :=
  Finset.sum_le_sum_of_subset_of_nonneg (seen_mono h) fun z _ _ => hf z

theorem eligible_at {z : α} (p : Entry (A z)) (v : List I) :
    eligible Z f A Q z (p.word v) ↔ total Z f A p.val.1 < Q := by
  refine ⟨?_,fun h => ⟨p,v,rfl,h⟩⟩
  rintro ⟨r,u,he,hu⟩
  rw [(Cut.unique p.property.1 r.property.1 p.property.2.1 r.property.2.1 he).1]
  exact hu

theorem eligible_mono (h : w <+: v) : picked Z f A Q w ⊆ picked Z f A Q v := by
  intro z hz
  obtain ⟨hz',p,u,hw,hu⟩ := Finset.mem_filter.mp hz
  obtain ⟨l,rfl⟩ := h
  exact Finset.mem_filter.mpr ⟨hz',p,u++l,by simp [hw,Cut.word],hu⟩

theorem picked_seen (Q : ℝ) : picked Z f A Q w ⊆ seen Z A w := by
  intro z hz
  obtain ⟨hz',p,u,rfl,_⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hz',(p.valid u).hit_mem⟩

theorem crossing (hQ : 0 < Q) (h : Q ≤ total Z f A w) :
    ∃ u x, u ++ [x] <+: w ∧ total Z f A u < Q ∧ Q ≤ total Z f A (u ++ [x]) := by
  induction w using List.reverseRecOn with
  | nil => simp [total,seen] at h; exact (hQ.not_ge h).elim
  | append_singleton w i ih =>
    by_cases hc : Q ≤ total Z f A w
    · obtain ⟨p,j,hp,h₀,h₁⟩ := ih hc
      exact ⟨p,j,hp.trans (List.prefix_append _ _),h₀,h₁⟩
    · exact ⟨w,i,List.prefix_refl _,lt_of_not_ge hc,h⟩

theorem picked_prefix (hf : ∀ z, 0 ≤ f z) (hp : u ++ [x] <+: w)
    (hl : total Z f A u < Q) (hu : Q ≤ total Z f A (u ++ [x])) :
    picked Z f A Q w = seen Z A (u ++ [x]) := by
  apply Finset.Subset.antisymm
  · intro z hz
    obtain ⟨hz',p,v,he,hv⟩ := Finset.mem_filter.mp hz
    have hw : p.val.1 <+: w := ⟨p.val.2::v,he.symm⟩
    have h : p.val.1.length < (u ++ [x]).length := by
      by_contra! h
      exact hv.not_ge (hu.trans (total_mono hf (shorter hp hw h)))
    have h' : p.val.1 ++ [p.val.2] <+: w := ⟨v,by simpa [Cut.word] using he.symm⟩
    have hh := shorter h' hp (by simp only [List.length_append,List.length_singleton] at h ⊢; omega)
    exact Finset.mem_filter.mpr ⟨hz',p.val.2,hh.subset (by simp),p.property.1⟩
  · intro z hz
    obtain ⟨hz',i,hi,hi'⟩ := Finset.mem_filter.mp hz
    obtain ⟨l,j,v,he,hj,hp',hh⟩ :=
      (Height.first_of_forall hi hi' (good := fun _ => True) (by simp)).split
    have hu' : l <+: u := by
      have he' := congrArg List.length he
      simp only [List.length_append,List.length_cons,List.length_nil] at he'
      exact shorter (show l <+: u ++ [x] from ⟨_,he.symm⟩) (List.prefix_append _ _) (by omega)
    exact eligible_mono hp (Finset.mem_filter.mpr ⟨hz',⟨(l,j),hj,hp',hh⟩,v,he,
      (total_mono hf hu').trans_lt hl⟩)

end Choose
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
