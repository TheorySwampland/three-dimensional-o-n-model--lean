module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Polar

/-! Verification of the single-site factor using positive binomially
log-concave weights. The formula is valid also at sites of degree zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

variable {ι : Type} [DecidableEq ι] {X Y : Finset ι} {m r : ℕ} {b : ℕ → ℝ}

theorem group_cases (h : Disjoint X Y) (i : ι) :
    (i ∈ X ∧ i ∉ Y) ∨ (i ∉ X ∧ i ∈ Y) ∨ (i ∉ X ∧ i ∉ Y) := by
  by_cases hi : i ∈ X
  · exact .inl ⟨hi,Finset.disjoint_left.mp h hi⟩
  by_cases hj : i ∈ Y
  · exact .inr (.inl ⟨hi,hj⟩)
  exact .inr (.inr ⟨hi,hj⟩)

theorem card_pair_inter {i j : ι} (h : i ≠ j) (X : Finset ι) :
    (({i,j} : Finset ι) ∩ X).card =
      (if i ∈ X then 1 else 0) + (if j ∈ X then 1 else 0) := by
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X
  · rw [Finset.insert_inter_of_mem hi,Finset.singleton_inter_of_mem hj,Finset.card_pair h]
    simp [hi,hj]
  · rw [Finset.insert_inter_of_mem hi,Finset.singleton_inter_of_notMem hj]
    simp [hi,hj]
  · rw [Finset.insert_inter_of_notMem hi,Finset.singleton_inter_of_mem hj]
    simp [hi,hj]
  · rw [Finset.insert_inter_of_notMem hi,Finset.singleton_inter_of_notMem hj]
    simp [hi,hj]

theorem hess_polar_two (hd : Disjoint X Y) (r : ℕ) (b : ℕ → ℝ) :
    hess (polar X Y 2 r b) = twoGroup X Y (b (r+2)) (b (r+1)) (b r) := by
  ext i j
  by_cases h : i = j
  · subst j
    rcases group_cases hd i with hi|hi|hi <;> simp [twoGroup,withinGroup,Matrix.vecMulVec_apply,mask,hi.1,hi.2]
  rw [hess_apply _ h,polar,Finset.card_pair h,card_pair_inter h]
  rcases group_cases hd i with hi|hi|hi <;>
    rcases group_cases hd j with hj|hj|hj <;>
      simp [twoGroup,withinGroup,Matrix.vecMulVec_apply,mask,hi.1,hi.2,hj.1,hj.2,
        Finset.insert_subset_iff,h]

theorem remaining_cards (hd : Disjoint X Y) (hx : X.card = m) (hy : Y.card = m)
    {u : Finset ι} (hu : u ⊆ X ∪ Y) (hn : u.card + 2 = m) :
    (X \ u).card = m - (u ∩ X).card ∧ (Y \ u).card = (u ∩ X).card + 2 := by
  have he : (u ∩ X).card + (u ∩ Y).card = u.card := by
    rw [← Finset.card_union_of_disjoint (hd.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left,Finset.inter_eq_left.mpr hu]
  have hl := Finset.card_sdiff_add_card_inter X u
  have hr := Finset.card_sdiff_add_card_inter Y u
  rw [Finset.inter_comm X] at hl
  rw [Finset.inter_comm Y] at hr
  omega

variable [Fintype ι]

theorem polar_quadratic (hd : Disjoint X Y) (hb : SiteWeights m b) (hr : r+2 ≤ m)
    (hx : X.card = m-r) (hy : Y.card = r+2) :
    OnePositive (hess (polar X Y 2 r b)) := by
  apply onePositive_twoGroup (a := b (r+2)) (b := b (r+1)) (c := b r)
    (S := X) (T := Y) (by omega) (by omega) (hb.1 _ hr)
    (hb.1 _ (by omega)).le _ (hess_symm _) (hess_polar_two hd _ _)
  rw [hx,hy]
  exact hb.2.reduced_le hr

theorem regular_site (hd : Disjoint X Y) (hx : X.card = m) (hy : Y.card = m)
    (hb : SiteWeights m b) : Regular m (polar X Y m 0 b) := by
  refine ⟨polar_nonneg hb (by simp) _ _,polar_degree _ _ _ _ _,?_,?_⟩
  · intro u hu
    by_cases h : u ⊆ X ∪ Y
    · obtain ⟨hl,hr⟩ := remaining_cards hd hx hy h hu
      rw [cut_polar h hu]
      have hi : (u ∩ X).card ≤ u.card := Finset.card_le_card Finset.inter_subset_left
      exact polar_quadratic (hd.mono Finset.sdiff_subset Finset.sdiff_subset) hb (by omega) hl hr
    · rw [cut_unsupported (polar_supported _ _ _ _ _) h]
      exact onePositive_hess_zero
  · intro u hu
    by_cases h : u ⊆ X ∪ Y
    · rw [cut_polar h (show u.card + (m-u.card) = m by omega)]
      have hi : (u ∩ X).card ≤ u.card := Finset.card_le_card Finset.inter_subset_left
      exact polar_joined hb (by omega) (by omega) _ _
    · rw [cut_unsupported (polar_supported _ _ _ _ _) h]
      exact joined_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
