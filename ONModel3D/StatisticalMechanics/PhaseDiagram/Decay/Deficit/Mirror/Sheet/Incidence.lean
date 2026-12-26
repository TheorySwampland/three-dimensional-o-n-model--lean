module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sheet.Motion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Finish.Piece

/-! How a retained label meets the ordinary moments of a refinement. A shared translation touches at most two moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sheet

open Finset

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Mirror.Insert (Rule Probe)
open Source (Within Steep Cancels moved gain)

variable {ι α : Type} {R : Rule ι α}

variable {κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
  {D C : Finset κ} {hit : ι → Finset κ} {s : Finset ι}

open Finish (active Pieces)

def used (hit : ι → Finset κ) (D : Finset κ) : Finset ι :=
  univ.filter fun i => ∃ k ∈ hit i, k ∈ D

omit [DecidableEq ι] in
theorem mem_used {i : ι} : i ∈ used hit D ↔ ∃ k ∈ hit i, k ∈ D := by simp [used]

omit [Fintype ι] [DecidableEq ι] in
theorem split_product {G : Type} [CommMonoid G] (F : κ → G)
    (hh : ∀ i j, i ≠ j → Disjoint (hit i) (hit j)) :
    ∏ k ∈ D, F k =
      (∏ i ∈ s, ∏ k ∈ D ∩ hit i, F k) * ∏ k ∈ D \ s.biUnion hit, F k := by
  have hd : (s : Set ι).PairwiseDisjoint fun i => D ∩ hit i :=
    fun i _ j _ hij => (hh i j hij).mono inter_subset_right inter_subset_right
  have he : s.biUnion (fun i => D ∩ hit i) = D ∩ s.biUnion hit := by
    ext k
    simp only [mem_biUnion, mem_inter]
    constructor
    · rintro ⟨i,hi,hk,hit⟩
      exact ⟨hk,i,hi,hit⟩
    · rintro ⟨hk,i,hi,hit⟩
      exact ⟨i,hi,hk,hit⟩
  rw [← prod_biUnion hd, he, prod_inter_mul_prod_sdiff]

variable [DecidableEq α] {A : Finset (Finset κ)}

/-- Each retained label has one or two active endpoints. Two endpoints require an
interpolation rule even if they happen to fall in the same moment. -/
def Incidence (R : Rule ι α) (hit : ι → Finset κ) (D : Finset κ) : Prop :=
  ∀ i, hit i ⊆ D ∧ (∃ k, hit i = {k}) ∨
    hit i ⊆ D ∧ (∃ k l, hit i = {k,l}) ∧ ∃ P, Insert.Split R i P

omit [DecidableEq κ] in
theorem unique_member (h : Pieces A) {C C' : Finset κ} {x : κ} (hc : C ∈ A) (hc' : C' ∈ A)
    (hx : x ∈ C) (hx' : x ∈ C') : C' = C :=
  by_contra fun hn => disjoint_left.1 (h.disjoint hc' hc hn) hx' hx

omit [DecidableEq ι] in
theorem touch (h : Incidence R hit (active A)) (ha : Pieces A) (i : ι) :
    Insert.Touch R A (used hit) i := by
  rcases h i with ⟨hs,k,he⟩ | ⟨hs,⟨k,l,he⟩,hp⟩
  · obtain ⟨C,hC,hk⟩ := Finish.mem_active.1 (hs (by rw [he]; exact mem_singleton_self k))
    refine ⟨C,hC,mem_used.2 ⟨k,by simp [he],hk⟩,.inl ?_⟩
    intro B hB hb
    obtain ⟨x,hx,hx'⟩ := mem_used.1 hb
    rw [he,mem_singleton] at hx
    subst x
    exact (mem_erase.1 hB).1 (unique_member ha hC (mem_erase.1 hB).2 hk hx')
  · obtain ⟨C,hC,hk⟩ := Finish.mem_active.1 (hs (show k ∈ hit i by simp [he]))
    obtain ⟨D,hD,hl⟩ := Finish.mem_active.1 (hs (show l ∈ hit i by simp [he]))
    have hc (B) (hB : B ∈ A.erase C) (hb : i ∈ used hit B) : B = D := by
      obtain ⟨x,hx,hx'⟩ := mem_used.1 hb
      rw [he,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ((mem_erase.1 hB).1 (unique_member ha hC (mem_erase.1 hB).2 hk hx')).elim
      · exact unique_member ha hD (mem_erase.1 hB).2 hl hx'
    refine ⟨C,hC,mem_used.2 ⟨k,by simp [he],hk⟩,?_⟩
    by_cases he' : D = C
    · exact .inl (fun B hB hb => (mem_erase.1 hB).1 ((hc B hB hb).trans he'))
    · exact .inr ⟨D,mem_erase.2 ⟨he',hD⟩,mem_used.2 ⟨l,by simp [he],hl⟩,
        fun B hB hb => (mem_erase.1 hB).1 (hc B (mem_erase.1 hB).2 hb),hp⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sheet
end
