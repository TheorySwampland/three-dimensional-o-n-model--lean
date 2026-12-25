module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Base.Shape

/-! Taking a label of a large rank out of a table, positive/ladder.md, the section on a label
near the end. Either the shape weight pays, or many of the remaining labels are close to it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Shape

open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ] {A : ℝ} {L T : ℕ} {h : ι → ℕ}

theorem load_sub_ge {m m' : ℕ} (hm : m' < m) (hL : L ≤ m) :
    load A L m' + (m:ℝ) ^ A ≤ load A L m := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+1 := ⟨m-1,by omega⟩
  rw [load_succ hL]
  exact add_le_add_left (load_mono A L (Nat.lt_succ_iff.mp hm)) _

theorem level_nonneg (t : ℕ) [Decidable (∃ a, h a ≤ t)] :
    0 ≤ if ∃ a, h a ≤ t then load A L (above h t) else 0 := by
  split_ifs
  · exact load_nonneg _ _ _
  · exact le_rfl

open scoped Classical in
/-- A gain of `g` on each of `w` levels. -/
theorem cost_gain (φ : κ ↪ ι) {b w : ℕ} {g : ℝ} (hb : b + w ≤ T)
    (hg : ∀ t, b ≤ t → t < b + w → (if ∃ y, (h ∘ φ) y ≤ t then load A L (above (h ∘ φ) t) else 0) + g ≤
      if ∃ a, h a ≤ t then load A L (above h t) else 0) :
    cost A L T (h ∘ φ) + w * g ≤ cost A L T h := by
  have h₁ : (w:ℝ) * g = ∑ t ∈ range T, if t ∈ Ico b (b+w) then g else 0 := by
    rw [← sum_filter,show (range T).filter (· ∈ Ico b (b+w)) = Ico b (b+w) from ?_,sum_const,
      Nat.card_Ico,nsmul_eq_mul,Nat.add_sub_cancel_left]
    ext t
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [h₁,cost,cost,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : t ∈ Ico b (b+w)
  · rw [ite_eq_left ht]
    exact hg t (mem_Ico.mp ht).1 (mem_Ico.mp ht).2
  · rw [ite_eq_right ht,add_zero]
    by_cases h₁ : ∃ y, (h ∘ φ) y ≤ t
    · rw [ite_eq_left h₁,ite_eq_left (h₁.imp' φ fun _ hb => hb : ∃ a, h a ≤ t)]
      exact load_mono A L (above_comp φ t)
    · rw [ite_eq_right h₁]
      exact level_nonneg t

/-- The alternative for a label `x` which is taken out, whose rank is between `r` and `2 * r`. -/
theorem insert_alternative (φ : κ ↪ ι) {x : ι} (hx : ∀ y, φ y ≠ x) (hT : ∀ a, h a ≤ T) {r w : ℕ}
    (hr : r ≤ #{a | h x ≤ h a}) (hr' : #{a | h x < h a} < 2*r) (h₀ : 1 ≤ L) (hL : L ≤ r) (hκ : L ≤ Fintype.card κ)
    (hA : 0 ≤ A) :
    cost A L T (h ∘ φ) + w * ((min r (Fintype.card κ) : ℕ) : ℝ) ^ A ≤ cost A L T h ∨
      (∃ y, (h (φ y) : ℤ) - h x ≤ w ∧ (h x : ℤ) - h (φ y) ≤ w) ∧
        Fintype.card κ < #{y | (h (φ y) : ℤ) - h x ≤ w ∧ (h x : ℤ) - h (φ y) ≤ w} + 2*r := by
  classical
  obtain ⟨z,-,hz⟩ := exists_min_image univ h ⟨x,mem_univ x⟩
  have hz' (a : ι) : h z ≤ h a := hz a (mem_univ a)
  have hp (m : ℕ) (hm : min r (Fintype.card κ) ≤ m) :
      ((min r (Fintype.card κ) : ℕ) : ℝ) ^ A ≤ (m:ℝ) ^ A :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) hA
  by_cases h₁ : h z + w ≤ h x
  · by_cases h₂ : w = 0
    · subst h₂
      left
      simpa using cost_comp φ
    left
    refine cost_gain φ (h₁.trans (hT x)) fun t ht ht' => ?_
    rw [ite_eq_left (⟨z,ht⟩ : ∃ a, h a ≤ t)]
    have h₃ : above (h ∘ φ) t < above h t := by
      rw [above,above,← card_map φ]
      refine card_lt_card (ssubset_iff_of_subset (fun a ha => ?_) |>.mpr
        ⟨x,mem_filter.mpr ⟨mem_univ x,by omega⟩,fun hx' => ?_⟩)
      · obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩
      · obtain ⟨b,-,hb⟩ := mem_map.mp hx'
        exact hx b hb
    have h₄ : r ≤ above h t := hr.trans (card_le_card fun a ha =>
      mem_filter.mpr ⟨mem_univ a,by have := (mem_filter.mp ha).2; omega⟩)
    have h₅ := load_sub_ge (A := A) h₃ (hL.trans h₄)
    have h₆ := hp _ ((min_le_left _ _).trans h₄)
    split_ifs
    · linarith
    · linarith [load_nonneg A L (above (h ∘ φ) t)]
  by_cases h₂ : ∃ y, h (φ y) ≤ h z + w
  · right
    push Not at h₁
    refine ⟨?_,?_⟩
    · obtain ⟨y,hy⟩ := h₂
      have := hz' (φ y)
      have := hz' x
      exact ⟨y,by omega,by omega⟩
    · have h₃ : (univ : Finset κ) ⊆
          ({y | (h (φ y) : ℤ) - h x ≤ w ∧ (h x : ℤ) - h (φ y) ≤ w} : Finset κ) ∪
            ({y | h x < h (φ y)} : Finset κ) := fun y _ => by
        have := hz' (φ y)
        have := hz' x
        rw [mem_union,mem_filter,mem_filter]
        by_cases hy : h x < h (φ y)
        · exact .inr ⟨mem_univ y,hy⟩
        · exact .inl ⟨mem_univ y,by omega,by omega⟩
      have h₄ : #{y | h x < h (φ y)} ≤ #{a | h x < h a} := by
        rw [← card_map φ]
        refine card_le_card fun a ha => ?_
        obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩
      have h₅ := (card_le_card h₃).trans (card_union_le _ _)
      rw [card_univ] at h₅
      omega
  · push Not at h₂
    left
    have hκ' : ∀ t, t < h z + w → Fintype.card κ ≤ above h t := fun t ht => by
      rw [above,← card_univ,← card_map φ]
      refine card_le_card fun a ha => ?_
      obtain ⟨b,-,rfl⟩ := mem_map.mp ha
      exact mem_filter.mpr ⟨mem_univ _,ht.trans (h₂ b)⟩
    obtain ⟨y⟩ : Nonempty κ := Fintype.card_pos_iff.mp (h₀.trans hκ)
    refine cost_gain φ ((h₂ y).le.trans (hT _)) fun t ht ht' => ?_
    rw [ite_eq_left (⟨z,ht⟩ : ∃ a, h a ≤ t),ite_eq_right,zero_add]
    · exact (hp _ ((min_le_right _ _).trans (hκ' t ht'))).trans (load_ge (hκ.trans (hκ' t ht')))
    · rintro ⟨y',hy'⟩
      exact absurd (hy'.trans_lt ht') (not_lt.mpr (h₂ y').le)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Shape
end
