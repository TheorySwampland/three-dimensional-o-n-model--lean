module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Edge
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Jam

/-! The number of the labels which are not updated in a layer is bounded by the positions alone:
by the contractions, the large, the jammed and the unstable clusters, lemma 12 of
research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Finset
open Table.Layer

variable {ι : Type} [Fintype ι]

open scoped Classical in
/-- The bound for the labels which are not updated between the scales `u` and `V`. -/
def burden (y : ι × Fin 3 → ℤ) (g : ℝ) {u V : ℝ} (h : u ≤ V) : ℕ :=
  contraction Set.univ y u + (large Set.univ y u + #{q | Jam y g h q} +
    2 * (contraction Set.univ y V - contraction Set.univ y u))

open scoped Classical in
/-- A set which leaves a vertex of every cluster except for some large, jammed or unstable ones. -/
theorem crowd_le {y : ι × Fin 3 → ℤ} {g u V : ℝ} (h : u ≤ V) (N : Finset ι)
    (hN : ∀ q : Cluster Set.univ y u, (∀ i, cluster Set.univ y u i = q → i ∈ N) →
      Stable Set.univ y h q → #{i | cluster Set.univ y u i = q} < 4 → Jam y g h q) :
    #N ≤ burden y g h := by
  let f := cluster Set.univ y u
  let Z : Finset (Cluster Set.univ y u) := univ.filter fun q => ∀ i, f i = q → i ∈ N
  have h1 : #N + Fintype.card (Cluster Set.univ y u) ≤ Fintype.card ι + #Z := by
    have e1 : #N = ∑ q : Cluster Set.univ y u, #{i ∈ N | f i = q} :=
      card_eq_sum_card_fiberwise fun _ _ => mem_univ _
    have e2 : Fintype.card ι = ∑ q : Cluster Set.univ y u, #{i | f i = q} := (sum_fiber f).symm
    have e3 : Fintype.card (Cluster Set.univ y u) = ∑ _q : Cluster Set.univ y u, 1 := by simp
    have e4 : #Z = ∑ q : Cluster Set.univ y u, if ∀ i, f i = q → i ∈ N then 1 else 0 := by
      rw [card_filter]
    rw [e1, e2, e3, e4, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    have hs : ({i ∈ N | f i = q} : Finset ι) ⊆ ({i | f i = q} : Finset ι) :=
      filter_subset_filter _ (subset_univ N)
    split_ifs with hq
    · exact Nat.add_le_add_right (card_le_card hs) 1
    · push Not at hq
      obtain ⟨i, hi, hiN⟩ := hq
      exact card_lt_card ((ssubset_iff_of_subset hs).2
        ⟨i, by simp [hi], fun k => hiN (mem_filter.1 k).1⟩)
  have h2 : Z ⊆ (univ.filter (fun q : Cluster Set.univ y u =>
      4 ≤ #{i | cluster Set.univ y u i = q}) ∪ univ.filter fun q => Jam y g h q) ∪
        univ.filter fun q => ¬ Stable Set.univ y h q := by
    intro q hq
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases a1 : 4 ≤ #{i | cluster Set.univ y u i = q}
    · exact .inl (.inl a1)
    by_cases a2 : Stable Set.univ y h q
    · exact .inl (.inr (hN q (mem_filter.1 hq).2 a2 (not_le.1 a1)))
    · exact .inr a2
  have h3 := (card_le_card h2).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (unstable_le Set.univ y h)))
  have h4 := contraction_add Set.univ y u
  unfold burden large
  omega

variable [DecidableEq ι] {K : Frame ι} {D : Finset (Finset (Option ι))} {J t : ℕ} {s : State ι}

omit [Fintype ι] in
theorem none_reach (hD : ∀ C ∈ D, none ∉ C) (h : Reach K 0 J (initial D) t s) :
    ∀ C ∈ s.blocks, none ∉ C := by
  induction h with
  | start => exact hD
  | step _ _ k ih =>
    cases k with
    | last _ _ => exact fun C hC => ih C (mem_erase.1 hC).2
    | merge c _ =>
      intro C hC
      rcases mem_insert.1 hC with rfl | hC
      · exact fun h => ih _ c.mem (mem_erase.1 h).2
      · exact ih C (mem_erase.1 hC).2
    | @split C f g U c hU =>
      intro B hB
      rcases mem_insert.1 hB with rfl | hB
      · intro h
        rcases mem_insert.1 h with h | h
        · exact absurd h (by simp)
        · exact ih _ c.mem (rest_subset C f g ((mem_parts.1 hU).2.2 h))
      rcases mem_insert.1 hB with rfl | hB
      · intro h
        rcases mem_insert.1 h with h | h
        · exact absurd h (by simp)
        · exact ih _ c.mem (rest_subset C f g (mem_sdiff.1 h).1)
      · exact ih B (mem_erase.1 hB).2
  | next _ _ _ ih => exact ih

open scoped Classical in
/-- The fixed insertion is outside every cluster of sites. Its block need not
have large diameter to meet both sides. -/
theorem burden_active {M u V g G : ℝ} (hM : 1 ≤ M) (hrel : ∀ f k, K.rel f k)
    (hnear : ∀ l, K.near l = M ^ l)
    (hfree : ∀ C ∈ s.blocks, ∀ i, ¬ K.free (t+1) C i → ∀ a, ∃ k, k ≠ i ∧ some k ∈ C ∧
      |pair a (point (position K.point) i - point (position K.point) k)| ≤ g)
    (hcov : ∀ i, ∃ C ∈ D, some i ∈ C)
    (hwide : ∀ C ∈ D, none ∈ C ∨ ∃ i k c, some i ∈ C ∧ some k ∈ C ∧
      G < |point (position K.point) i c - point (position K.point) k c|)
    (hu : 0 ≤ u) (h : u ≤ V) (huM : Fintype.card ι * u ≤ M ^ (t+1)) (huG : Fintype.card ι * u ≤ G)
    (hV : M ^ (t+1) ≤ V) (hr : Reach K 0 J (initial D) t s)
    (hc : ∀ C f k, ¬ Close K (t+1) s C f k) :
    #{i | ¬ State.Free K (t+1) s i} ≤ burden (position K.point) g h := by
  generalize hy : position K.point = y at hfree hwide ⊢
  have hpt (i : ι) (c : Fin 3) : point y i c = (K.point i c : ℝ) := by rw [← hy]; rfl
  refine crowd_le h _ fun q hq hs _ => ⟨hs, ?_⟩
  let p (o : Option ι) : Prop := ∃ i, o = some i ∧ cluster Set.univ y u i = q
  have hp (i : ι) : p (some i) ↔ cluster Set.univ y u i = q :=
    ⟨fun ⟨k, e, hk⟩ => by rwa [Option.some.inj e], fun h => ⟨i, rfl, h⟩⟩
  have hside : ∀ l ≤ t + 1, ∀ f k, Near (K.near l) (K.point f) (K.point k) →
      (p (some f) ↔ p (some k)) := by
    intro l hl f k hn
    rw [hp, hp]
    have hm := merge_of_near (y := y) h (i := f) (k := k) fun c => by
      have h2 := hn c
      rw [hnear, Int.cast_sub, ← hpt, ← hpt] at h2
      exact h2.trans ((pow_le_pow_right₀ hM hl).trans hV)
    exact ⟨fun e => hs _ (by rw [← hm, e]), fun e => hs _ (by rw [hm, e])⟩
  obtain ⟨i₀, hi₀⟩ := cluster_surjective Set.univ y u q
  obtain ⟨C₀, hC₀, hiC₀⟩ := hcov i₀
  have hcross : ∃ C ∈ D, Crosses p C := by
    refine ⟨C₀, hC₀, ⟨_, hiC₀, (hp i₀).2 hi₀⟩, ?_⟩
    rcases hwide C₀ hC₀ with hnone | ⟨i, k, c, hi, hk, hfar⟩
    · exact ⟨none, hnone, by simp [p]⟩
    by_contra hn
    push Not at hn
    have e1 := (hp i).1 (hn _ hi)
    have e2 := (hp k).1 (hn _ hk)
    exact absurd ((cluster_near hu (e1.trans e2.symm) c).trans huG) (not_le.2 hfar)
  obtain ⟨C, hC, ⟨o, hoC, i, rfl, hi⟩, -⟩ := Crosses.reach hr hside hcross
  refine ⟨i, hi, fun a => ?_⟩
  have hnf : ¬ K.free (t+1) C i := fun hf => (mem_filter.1 (hq i hi)).2 ⟨C, hC, hoC, hf⟩
  obtain ⟨k, hki, hkC, hk⟩ := hfree C hC i hnf a
  refine ⟨k, fun e => ?_, hk⟩
  have hn (i k : ι) (hi : cluster Set.univ y u i = q) (hk : cluster Set.univ y u k = q) :
      Near (K.near (t+1)) (K.point i) (K.point k) := fun c => by
    rw [hnear, Int.cast_sub, ← hpt, ← hpt]
    exact (cluster_near hu (hi.trans hk.symm) c).trans huM
  rcases le_total (s.time i) (s.time k) with ht | ht
  · exact hc C i k ⟨hC, hoC, hkC, hki.symm, hrel _ _, hn i k hi e, ht⟩
  · exact hc C k i ⟨hC, hkC, hoC, hki, hrel _ _, hn k i e hi, ht⟩

open scoped Classical in
/-- Lemma 12, first part: the bound for the labels which are not updated in the layer `t + 1`. -/
theorem burden_reach {M u V g G : ℝ} (hM : 1 ≤ M) (hrel : ∀ f k, K.rel f k)
    (hnear : ∀ l, K.near l = M ^ l)
    (hfree : ∀ C i, none ∉ C → ¬ K.free (t+1) C i → ∀ a, ∃ k, k ≠ i ∧ some k ∈ C ∧
      |pair a (point (position K.point) i - point (position K.point) k)| ≤ g)
    (h1D : ∀ C ∈ D, none ∉ C) (hcov : ∀ i, ∃ C ∈ D, some i ∈ C)
    (hwide : ∀ C ∈ D, ∃ i k c, some i ∈ C ∧ some k ∈ C ∧
      G < |point (position K.point) i c - point (position K.point) k c|)
    (hu : 0 ≤ u) (h : u ≤ V) (huM : Fintype.card ι * u ≤ M ^ (t+1)) (huG : Fintype.card ι * u ≤ G)
    (hV : M ^ (t+1) ≤ V) (hr : Reach K 0 J (initial D) t s)
    (hc : ∀ C f k, ¬ Close K (t+1) s C f k) :
    #{i | ¬ State.Free K (t+1) s i} ≤ burden (position K.point) g h := by
  exact burden_active hM hrel hnear (fun C hC i => hfree C i (none_reach h1D hr C hC))
    hcov (fun C hC => .inr (hwide C hC)) hu h huM huG hV hr hc

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
