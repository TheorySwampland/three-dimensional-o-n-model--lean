module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Cut.Two
import Mathlib.Tactic.Ring

/-! # Reading a finite set of tips

The common measurement uses a single joint register. Expand the
conditional information of all the tips in any order, moving each
previous reading back into the lower buffer of the next port. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Cut

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition Finset
open Arm.Opening.Finite
open Rim.Cut (Cap port)

variable {Ω A T C W K₁ K₂ U : Finset Site} {R : Finset Site → Finset Site → ℝ}
    {ι : Type*} [Fintype ι] {Y P H B : ι → Finset Site}

private theorem read (h : Law Ω R)
    (hA : A ⊆ Ω) (hT : T ⊆ Ω) (hC : C ⊆ Ω)
    (hAT : Disjoint A T) (hAC : Disjoint A C) (hTC : Disjoint T C)
    (hY : ∀ i, Y i ⊆ C \ W)
    (hYY : Pairwise (fun i j => Disjoint (Y i) (Y j)))
    (hcap : ∀ i, Cap Ω A C T (Y i) (univ.biUnion Y \ Y i) (P i) (H i) (B i)) :
    cmi (R ∅) A (T ∪ (C \ univ.biUnion Y)) (univ.biUnion Y) ≤
      ∑ i, fee (R ∅) (P i) (H i) (B i) := by
  classical
  let J := T ∪ (C \ univ.biUnion Y)
  have hj : J ⊆ Ω := union_subset hT (sdiff_subset.trans hC)
  have hi (i : ι) : Y i ⊆ univ.biUnion Y :=
    fun _ hy => mem_biUnion.mpr ⟨i,mem_univ _,hy⟩
  have hj' : J ⊆ C ∪ T := union_subset subset_union_right (sdiff_subset.trans subset_union_left)
  suffices hu : ∀ I : Finset ι, cmi (R ∅) A J (I.biUnion Y) ≤
      ∑ i ∈ I, fee (R ∅) (P i) (H i) (B i) from hu _
  intro I
  induction I using Finset.induction_on with
  | empty =>
    simp [cmi,add_sub_cancel_right]
  | @insert i I hI ih =>
    have hc := hcap i
    have hm : I.biUnion Y ⊆ C := by
      intro z hz
      obtain ⟨j,_,hy⟩ := mem_biUnion.mp hz
      exact (mem_sdiff.mp (hY _ hy)).1
    have hv : J ∪ I.biUnion Y ⊆ C ∪ T := union_subset hj' (hm.trans subset_union_left)
    have hh : H i ⊆ J := by
      have hl := hc.lower
      rw [union_sdiff_of_subset (hi i)] at hl
      exact hl.trans subset_union_right
    have hy : Disjoint (Y i) (J ∪ I.biUnion Y) := by
      refine disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hTC.symm.mono_left
        ((hY i).trans sdiff_subset),disjoint_sdiff_self_right.mono_left (hi i)⟩,?_⟩
      refine disjoint_left.mpr fun z h₁ h₂ => ?_
      obtain ⟨j,hj'',hz⟩ := mem_biUnion.mp h₂
      exact disjoint_left.mp (hYY (show i ≠ j from fun he => hI (he.symm ▸ hj''))) h₁ hz
    have ha := port h hc.box hc.ph hc.pb hc.hb hA hc.inside
      (union_subset hj (hm.trans hC)) hc.apart hy (hc.outer.mono_left hv)
      (hh.trans subset_union_left) (disjoint_union_right.mpr ⟨hAC,hAT⟩ |>.mono_right hv)
    rw [biUnion_insert,union_comm,cmi_chain,sum_insert hI,add_comm (fee ..)]
    exact add_le_add ih ha

/-- One port per tip with a common buffer away from the entire record. -/
theorem bound {c : ℝ} (h : Law Ω R)
    (hA : A ⊆ Ω) (hT : T ⊆ Ω) (hC : C ⊆ Ω)
    (hAT : Disjoint A T) (hAC : Disjoint A C) (hTC : Disjoint T C)
    (hW : W ⊆ C) (hK : K₁ ⊆ C \ W) (hK₂ : K₂ = (C \ W) \ K₁)
    (hY : ∀ i, Y i ⊆ C \ W) (hYY : Pairwise (fun i j => Disjoint (Y i) (Y j))) (hU : U ⊆ W)
    (h₀ : info R ∅ (A ∪ K₁) (T ∪ K₂) ≤ c)
    (h₁ : info R (univ.biUnion Y) (W \ U) (Ω \ (T ∪ C)) ≤ c)
    (h₂ : info R (univ.biUnion Y) U (A ∪ T ∪ ((C \ W) \ univ.biUnion Y)) ≤ c)
    (hcap : ∀ i, Cap Ω A C T (Y i) (univ.biUnion Y \ Y i) (P i) (H i) (B i)) :
    cmi (R ∅) A C T ≤ 3*c + ∑ i, fee (R ∅) (P i) (H i) (B i) := by
  have hy : univ.biUnion Y ⊆ C \ W := by
    intro z hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    exact hY i hi
  have ht := Rim.Cut.estimate h hA hT hC hAT hAC hTC hW hK hK₂ hy
    (empty_subset _) (by simp) hU h₀
    (by simpa only [union_empty] using h₁) (by simpa only [union_empty] using h₂)
  have hz (D : Finset Site) : cmi (R ∅) A D ∅ = 0 := by
    rw [cmi,union_empty,union_empty]
    ring
  rw [hz,add_zero] at ht
  refine ht.trans (add_le_add le_rfl ?_)
  exact read h hA hT hC hAT hAC hTC hY hYY hcap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Cut
end
