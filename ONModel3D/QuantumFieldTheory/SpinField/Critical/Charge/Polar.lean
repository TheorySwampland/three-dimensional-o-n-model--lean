module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Choose

/-! The two-colour polarization of a positive sequence. A coordinate cut
removes the selected variables and shifts the index by the number of
selected variables of the first colour. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

variable {ι : Type} [DecidableEq ι] {X Y u : Finset ι} {m d r : ℕ} {b : ℕ → ℝ}

def polar (X Y : Finset ι) (d r : ℕ) (b : ℕ → ℝ) : Poly ι :=
  fun s => if s ⊆ X ∪ Y ∧ s.card = d then b (r + (s ∩ X).card) else 0

theorem polar_supported (X Y : Finset ι) (d r : ℕ) (b : ℕ → ℝ) :
    Supported (X ∪ Y) (polar X Y d r b) := by
  intro s hs
  by_contra h
  simp [polar,h] at hs

theorem polar_degree (X Y : Finset ι) (d r : ℕ) (b : ℕ → ℝ) :
    Degree d (polar X Y d r b) := by
  intro s hs
  by_contra h
  simp [polar,h] at hs

theorem polar_nonneg (hb : SiteWeights m b) (hr : r+d ≤ m) (X Y : Finset ι) :
    0 ≤ polar X Y d r b := by
  intro s
  change 0 ≤ _
  unfold polar
  split
  · next h =>
      have hi : (s ∩ X).card ≤ s.card := Finset.card_le_card Finset.inter_subset_left
      exact (hb.1 _ (by omega)).le
  · exact le_rfl

theorem cut_unsupported {A : Finset ι} {f : Poly ι} (hf : Supported A f) (hu : ¬u ⊆ A) :
    cut u f = 0 := by
  ext s
  have h : f (u ∪ s) = 0 := by
    by_contra hs
    exact hu (Finset.union_subset_iff.mp (hf _ hs)).1
  simp [cut,h]

theorem cut_polar (hu : u ⊆ X ∪ Y) (hd : u.card + d = m) (b : ℕ → ℝ) :
    cut u (polar X Y m 0 b) = polar (X \ u) (Y \ u) d (u ∩ X).card b := by
  ext s
  have hsub : s ⊆ X \ u ∪ Y \ u ↔ s ⊆ X ∪ Y ∧ Disjoint s u := by
    rw [← Finset.union_sdiff_distrib,Finset.subset_sdiff]
  by_cases h : Disjoint u s
  · have hcard : (u ∪ s).card = m ↔ s.card = d := by
      rw [Finset.card_union_of_disjoint h]
      omega
    have hi : Disjoint (u ∩ X) (s ∩ X) :=
      h.mono Finset.inter_subset_left Finset.inter_subset_left
    have he : s ∩ (X \ u) = s ∩ X := by
      rw [← Finset.inter_sdiff_assoc,Finset.sdiff_eq_self_of_disjoint
        (h.symm.mono_left Finset.inter_subset_left)]
    simp only [cut,h,ite_true,polar,Finset.union_subset_iff,hu,true_and,hcard,hsub,
      h.symm,and_true,he,Finset.union_inter_distrib_right,Finset.card_union_of_disjoint hi,zero_add]
  · have h' : ¬Disjoint s u := fun hh => h hh.symm
    simp [cut,polar,h,hsub,h']

theorem joined_of_full_support {A : Finset ι} {f : Poly ι} (hs : Supported A f)
    (hf : Degree d f) (hd : 2 ≤ d) (hp : ∀ s ⊆ A, s.card = d → f s ≠ 0) : Joined f := by
  intro p h
  by_cases he : ∃ s, f s ≠ 0
  · obtain ⟨s,hs'⟩ := he
    have ha := Finset.card_le_card (hs _ hs')
    rw [hf s hs'] at ha
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    refine ⟨p i,?_⟩
    intro t ht j hj
    have hu : ({j,i} : Finset ι) ⊆ A :=
      Finset.insert_subset (hs _ ht hj) (Finset.singleton_subset_iff.mpr hi)
    obtain ⟨v,hv,hv',hv''⟩ :=
      Finset.exists_subsuperset_card_eq hu (Finset.card_le_two.trans hd) ha
    exact h v (hp _ hv' hv'') _ (hv (by simp)) _ (hv (by simp))
  · exact ⟨0,fun s hs => (he ⟨s,hs⟩).elim⟩

theorem polar_joined (hb : SiteWeights m b) (hr : r+d ≤ m) (hd : 2 ≤ d)
    (X Y : Finset ι) : Joined (polar X Y d r b) := by
  apply joined_of_full_support (polar_supported X Y d r b) (polar_degree X Y d r b) hd
  intro s hs he
  have hi : (s ∩ X).card ≤ s.card := Finset.card_le_card Finset.inter_subset_left
  simpa [polar,hs,he] using (hb.1 (r + (s ∩ X).card) (by omega)).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
