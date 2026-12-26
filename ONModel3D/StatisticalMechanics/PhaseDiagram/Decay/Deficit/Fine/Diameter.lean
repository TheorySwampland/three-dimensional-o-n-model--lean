module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Box
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Dyadic

/-! Stop expanding the widest cells once every remaining displacement is small
compared with the current diameter. Each slot is expanded at most once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset Cumulant.Count

variable {ι : Type} [DecidableEq ι] {D T U : Finset ι} {d : ι → ℕ} {x z : ι → Site}
  {s t : ℝ} {f : (ι → Site) → ℝ}

theorem shift_dist (ht : 0 ≤ t) (hz : ∀ i ∈ U, ∀ c, |(z i c:ℝ)| ≤ t) (x : ι → Site)
    (i : ι) (c : Fin 3) : |(shifted x z U i c:ℝ) - x i c| ≤ t := by
  by_cases hi : i ∈ U
  · simpa [shifted,hi] using hz i hi c
  simpa [shifted,hi] using ht

theorem narrow_shift (h : Narrow s x) (ht : 0 ≤ t) (hz : ∀ i ∈ U, ∀ c, |(z i c:ℝ)| ≤ t) :
    Narrow (s+t) (shifted x z U) := by
  intro i j c
  have h₁ := abs_le.mp (shift_dist ht hz x i c)
  have h₂ := abs_le.mp (shift_dist ht hz x j c)
  have h₃ := abs_le.mp (h i j c)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The slots in `T` remain as differences. In the other slots `U` specifies
which endpoint is used. -/
structure End (D : Finset ι) (d : ι → ℕ) (z : ι → Site) (f : (ι → Site) → ℝ)
    (x : ι → Site) (T U : Finset ι) : Prop where
  rest : T ⊆ D
  used : U ⊆ D \ T
  small : ∀ i ∈ T, ¬Narrow (50*d i) (shifted x z U)
  large : ∀ i ∈ D \ T, Narrow (51*d i) (shifted x z U)
  term : |mixed D f x z| ≤ 2^#D * |mixed T f (shifted x z U) z|

theorem exists_end (D : Finset ι) (x : ι → Site)
    (hz : ∀ i ∈ D, ∀ c, |z i c| ≤ (d i:ℤ)) (f : (ι → Site) → ℝ) :
    ∃ T U, End D d z f x T U := by
  classical
  induction D using Finset.strongInductionOn generalizing x with
  | _ D ih =>
    by_cases h : ∀ i ∈ D, ¬Narrow (50*d i) x
    · refine ⟨D,∅,Subset.rfl,empty_subset _,by rwa [shifted_empty],by simp,?_⟩
      rw [shifted_empty]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))
    push Not at h
    obtain ⟨j,hj,hj'⟩ := h
    obtain ⟨i,hi,hmax⟩ := exists_max_image D d ⟨j,hj⟩
    let A := D.erase i
    have has : A ⊆ D := erase_subset _ _
    have ha : A ⊂ D := erase_ssubset hi
    obtain ⟨V,hv,hb⟩ := mixed_term (f := f) has x z
    obtain ⟨T,U,e⟩ := ih A ha (shifted x z V) (fun l hl => hz _ (has hl))
    have hvu : Disjoint V U := Disjoint.mono hv (e.used.trans sdiff_subset) sdiff_disjoint
    have he := shifted_twice hvu x z
    have hu : V ∪ U ⊆ D \ T := by
      intro k hk
      rcases mem_union.mp hk with hk | hk
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp (hv hk)).1, fun ht =>
          (mem_sdiff.mp (hv hk)).2 (e.rest ht)⟩
      exact mem_sdiff.mpr ⟨has (mem_sdiff.mp (e.used hk)).1,(mem_sdiff.mp (e.used hk)).2⟩
    refine ⟨T,V ∪ U,e.rest.trans has,hu,by rw [← he]; exact e.small,?_,?_⟩
    · intro k hk
      by_cases hki : k = i
      · subst k
        have hip : Narrow (50*d i) x := by
          have hij : (d j:ℝ) ≤ d i := by exact_mod_cast hmax j hj
          exact fun a b c => (hj' a b c).trans (by linarith)
        rw [show 51*(d i:ℝ) = 50*d i + d i by ring]
        refine narrow_shift hip (by positivity) fun l hl c => ?_
        have hl' := (mem_sdiff.mp (hu hl)).1
        exact_mod_cast (hz l hl' c).trans (Int.ofNat_le.mpr (hmax l hl'))
      rw [← he]
      obtain ⟨hk,hkt⟩ := mem_sdiff.mp hk
      exact e.large k (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hki,hk⟩,hkt⟩)
    · rw [← he]
      refine hb.trans ((mul_le_mul_of_nonneg_left e.term (by positivity)).trans_eq ?_)
      rw [← mul_assoc, ← pow_add, card_sdiff_of_subset has,
        Nat.sub_add_cancel (card_le_card has)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
