module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Coin

/-! Adaptive sampling of disjoint edge blocks when every block is open with
probability at least q. The number of failed queries has a geometric tail,
and a component of the graph is found by such queries,
continuity/scalar-variance/projection.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

variable {V E ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq ι]
  {T : ι → Finset E} {pick : Finset ι → (E → Bool) → Option ι}
  {C : Finset ι} {p : E → ℝ} {q : ℝ}

theorem history_le (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (hq : q ≤ 1)
    (hd : (C : Set ι).PairwiseDisjoint T) (hb : ∀ c ∈ C, q ≤ ∏ e ∈ T c, p e)
    (ha : Reveal.Adapted T pick) (j : ℕ)
    {D : Finset ι} (hs : D ⊆ C) (A : Set (E → Bool))
    (hA : ∀ ω τ, (∀ e, e ∉ D.biUnion T → ω e = τ e) → (ω ∈ A ↔ τ ∈ A)) :
    prob p (A ∩ Reveal.failed T pick j D) ≤ prob p A * (1 - q)^j := by
  have hq : 0 ≤ 1 - q := sub_nonneg.mpr hq
  induction j generalizing D A with
  | zero => simp [Reveal.failed]
  | succ j ih =>
    let H (c : ι) := {ω | ω ∈ A ∧ pick D ω = some c}
    let B (c : ι) := H c \ Reveal.opened (T c)
    let G (c : ι) := B c ∩ Reveal.failed T pick j (D.erase c)
    have hdis : (D : Set ι).PairwiseDisjoint H := by
      intro c _ d _ hcd
      exact Set.disjoint_left.mpr fun _ hc hd' => hcd (Option.some.inj (hc.2.symm.trans hd'.2))
    have hg : (D : Set ι).PairwiseDisjoint G := fun _ hc _ hd' hcd =>
      (hdis hc hd' hcd).mono (fun _ h => h.1.1) (fun _ h => h.1.1)
    have he : A ∩ Reveal.failed T pick (j+1) D = ⋃ c ∈ D, G c := by
      ext ω
      simp only [Reveal.failed, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
        G, B, H, Set.mem_sdiff, exists_prop]
      constructor
      · rintro ⟨hω, c, hc, hpick, hno, htail⟩
        exact ⟨c, hc, ⟨⟨hω, hpick⟩, hno⟩, htail⟩
      · rintro ⟨c, hc, ⟨⟨hω, hpick⟩, hno⟩, htail⟩
        exact ⟨hω, c, hc, hpick, hno, htail⟩
    have hH (c : ι) (ω τ : E → Bool) (h : ∀ e, e ∉ D.biUnion T → ω e = τ e) :
        ω ∈ H c ↔ τ ∈ H c :=
      and_congr (hA _ _ h) (by rw [ha _ _ _ h])
    have hstep (c : ι) (hc : c ∈ D) : prob p (G c) ≤ prob p (H c) * (1 - q)^(j+1) := by
      have hind : prob p (B c) = prob p (H c) * (1 - ∏ e ∈ T c, p e) :=
        prob_not_opened p (H c) (T c) fun ω τ h =>
          hH c ω τ (fun e he' => h e fun hmem => he' (Finset.mem_biUnion.mpr ⟨c,hc,hmem⟩))
      have hB (ω τ : E → Bool) (h : ∀ e, e ∉ (D.erase c).biUnion T → ω e = τ e) :
          ω ∈ B c ↔ τ ∈ B c := by
        have he' (e) (hmem : e ∈ T c) : ω e = τ e := by
          apply h
          intro hin
          obtain ⟨d, hdc, hed⟩ := Finset.mem_biUnion.mp hin
          exact Finset.disjoint_left.mp (hd (hs (Finset.mem_of_mem_erase hdc)) (hs hc)
            (Finset.ne_of_mem_erase hdc)) hed hmem
        refine and_congr (hH c ω τ fun e hnot => h e fun he'' =>
          hnot (Finset.biUnion_subset_biUnion_of_subset_left T (Finset.erase_subset c D) he''))
          (not_congr ?_)
        exact forall_congr' fun e => forall_congr' fun hmem => by rw [he' e hmem]
      refine (ih ((Finset.erase_subset c D).trans hs) (B c) hB).trans ?_
      rw [hind, pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (hb c (hs hc)) _) (prob_nonneg hp _)) (pow_nonneg hq _)
    rw [he, prob_biUnion p D G hg]
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [← Finset.sum_mul, ← prob_biUnion p D H hdis]
    refine mul_le_mul_of_nonneg_right (prob_mono hp ?_) (pow_nonneg hq _)
    exact Set.iUnion₂_subset fun _ _ _ h => h.1

theorem failed_le (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (hq : q ≤ 1)
    (hd : (C : Set ι).PairwiseDisjoint T) (hb : ∀ c ∈ C, q ≤ ∏ e ∈ T c, p e)
    (ha : Reveal.Adapted T pick) (j : ℕ) :
    prob p (Reveal.failed T pick j C) ≤ (1 - q)^j := by
  simpa only [Set.univ_inter, prob_univ, one_mul] using
    history_le hp hq hd hb ha j (Finset.Subset.refl C) Set.univ (fun _ _ _ => Iff.rfl)

/-- If at least half of the blocks touch the component of `B` in every
half of the family and opening a block joins it to `x`, then `x` is rarely
left outside this component. -/
theorem graph_le (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (hq : q ≤ 1)
    (hd : (C : Set ι).PairwiseDisjoint T) (hb : ∀ c ∈ C, q ≤ ∏ e ∈ T c, p e)
    (G : (E → Bool) → SimpleGraph V) (B : Set V) (U : ι → Set V) (x : V)
    (hm : Monotone G)
    (hdrop : ∀ D ⊆ C, ∀ ω, ∀ ⦃u v⦄, (G ω).Adj u v →
      (G (Reveal.mask T D ω)).Adj u v ∨ ∃ c ∈ D, u ∈ U c)
    (hconnect : ∀ c ∈ C, ∀ ω ∈ Reveal.opened (T c), ∀ u ∈ U c, (G ω).Reachable u x) :
    prob p {ω | x ∉ Reveal.cluster (G ω) B ∧
      ∀ D ⊆ C, C.card ≤ 2*D.card → ∃ c ∈ D, ∃ u ∈ U c, u ∈ Reveal.cluster (G ω) B} ≤
      (1 - q)^((C.card+1)/2) := by
  let hit (D : Finset ι) (ω : E → Bool) (c : ι) :=
    ∃ u ∈ U c, u ∈ Reveal.cluster (G (Reveal.mask T D ω)) B
  have ha : Reveal.Adapted T (Reveal.selectHit hit) :=
    Reveal.adapted_selectHit fun D ω τ h c _ => by
      unfold hit
      rw [Reveal.mask_eq h]
  refine (prob_mono hp ?_).trans (failed_le hp hq hd hb ha _)
  intro ω h
  refine Reveal.failed_of_hits (C := C) (success := {ω | x ∈ Reveal.cluster (G ω) B})
    (full := fun ω c => ∃ u ∈ U c, u ∈ Reveal.cluster (G ω) B) ?_ ?_
    h.1 h.2 _ (Finset.Subset.refl _) (by omega)
  · intro D hs ω hstop c hc hfull
    obtain ⟨u, hu, hr⟩ := hfull
    exact hstop c hc ⟨u, hu, Reveal.cluster_subset_of_stop (hdrop D hs ω) hstop hr⟩
  · intro D hs ω c hc hh ho
    obtain ⟨u, hu, y, hy, hr⟩ := hh
    exact ⟨y, hy, (hr.mono (hm (Reveal.mask_le T D ω))).trans (hconnect c (hs hc) ω ho u hu)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
