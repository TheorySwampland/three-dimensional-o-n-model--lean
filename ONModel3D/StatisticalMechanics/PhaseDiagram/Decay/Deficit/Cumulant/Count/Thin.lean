module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Along
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Jam

/-! The rank of the contracted rows for labels in a thin layer, lemma 12 of
research/phase-diagram/work/deficit-merge.md: every cluster without an exceptional label gives its
first coordinate, and every jammed one of them `5 / 4` along the layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Finset Module
open Table.Rank Table.Layer Table.Position

section Linear

variable {W : Type} [DecidableEq W]

/-- The first coordinate and the coordinates of the vertices in `E` are removed. -/
def kill (E : Finset W) : (W × Fin 3 → ℝ) →ₗ[ℝ] (W × Fin 3 → ℝ) where
  toFun u p := if p.1 ∈ E ∨ p.2 = 0 then 0 else u p
  map_add' u v := by ext p; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' a u := by ext p; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

variable [Fintype W]

/-- The first coordinates of the vertices outside of `E` split off. -/
theorem kill_rank (E : Finset W) (S : Submodule ℝ (W × Fin 3 → ℝ))
    (hS : ∀ q ∉ E, (Pi.single (q, 0) 1 : W × Fin 3 → ℝ) ∈ S) :
    #Eᶜ + finrank ℝ (S.map (kill E)) ≤ finrank ℝ S := by
  have h := LinearMap.finrank_range_add_finrank_ker ((kill E).domRestrict S)
  rw [LinearMap.range_domRestrict] at h
  let v (q : ↥Eᶜ) : LinearMap.ker ((kill E).domRestrict S) :=
    ⟨⟨Pi.single (q.1, 0) 1, hS q.1 (mem_compl.1 q.2)⟩, by
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
      ext p
      simp only [kill, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      split_ifs with hp
      · rfl
      · push Not at hp
        exact Pi.single_eq_of_ne (fun e => hp.2 (by rw [e])) _⟩
  have hv : LinearIndependent ℝ v := by
    have h1 : LinearIndependent ℝ fun q : ↥Eᶜ => (Pi.single (q.1, 0) 1 : W × Fin 3 → ℝ) := by
      have h2 := (Pi.basisFun ℝ (W × Fin 3)).linearIndependent.comp
        (fun q : ↥Eᶜ => ((q.1, 0) : W × Fin 3)) fun a b e => Subtype.ext (Prod.mk.inj e).1
      refine (linearIndependent_equiv' (Equiv.refl _) ?_).1 h2
      funext q; simp
    exact LinearIndependent.of_comp (S.subtype ∘ₗ (LinearMap.ker ((kill E).domRestrict S)).subtype) h1
  have h2 := hv.fintype_card_le_finrank
  rw [Fintype.card_coe] at h2
  omega

/-- Functions on the vertices, extended by zero to one more vertex for every coordinate. -/
def widen (W : Type) : (W × Fin 3 → ℝ) →ₗ[ℝ] (W ⊕ W × Fin 3 → Fin 3 → ℝ) where
  toFun u p c := p.elim (fun q => u (q, c)) fun _ => 0
  map_add' u v := by ext p c; cases p <;> simp
  map_smul' a u := by ext p c; cases p <;> simp

end Linear

variable {ι : Type} [Fintype ι] {y : ι × Fin 3 → ℤ} {mask : Fin 2 → ι → Prop} {τ : Fin 2 → ℝ}

theorem push_first {W : Type} [DecidableEq W] (f : ι → W) {n : Fin 2} {i : ι} (h : mask n i) :
    push f (linear (rows mask) (.inr (n, i))) = Pi.single (f i, 0) 1 := by
  classical
  have e : linear (rows mask) (.inr (n, i)) = Pi.single (i, 0) 1 := by
    funext p
    simp only [linear, rows, h, true_and, Pi.single_apply]
    split_ifs <;> simp
  rw [e, push_single]

/-- Two directions along the layer have partners in different clusters. -/
theorem along_ne {u V g : ℝ} (hu : 0 ≤ u) (h : u ≤ V)
    (hV : 3 * (g + 4 * (Fintype.card ι * u)) ≤ V) {i k l : ι}
    (hs : Stable Set.univ y h (cluster Set.univ y u i))
    (hk : cluster Set.univ y u k ≠ cluster Set.univ y u i) {m n : Fin 3} (hmn : m ≠ n)
    (h1 : |pair (along m) (point y i - point y k)| ≤ g)
    (h2 : |pair (along n) (point y i - point y l)| ≤ g) (hd : |(y (i, 0) : ℝ) - y (k, 0)| ≤ V) :
    cluster Set.univ y u k ≠ cluster Set.univ y u l := fun e => by
  have a3 := along_le hmn (pair_move hu rfl rfl h1) (pair_move hu rfl e.symm h2)
  have hb : 2 * (g + 4 * (Fintype.card ι * u)) ≤ V := by
    have h0 := (abs_nonneg _).trans h1
    have : 0 ≤ (Fintype.card ι : ℝ) * u := by positivity
    linarith
  have a4 := merge_of_near (y := y) h (i := i) (k := k) fun c => by
    fin_cases c
    · exact hd
    · exact a3.1.trans hb
    · exact a3.2.trans hb
  exact hk (hs _ a4.symm)

/-- In a thin layer a jammed cluster needs three other ones. -/
theorem jam_four {u V g : ℝ} (hu : 0 ≤ u) (h : u ≤ V)
    (hV : 3 * (g + 4 * (Fintype.card ι * u)) ≤ V)
    (hd : ∀ i k, |(y (i, 0) : ℝ) - y (k, 0)| ≤ V) {q : Cluster Set.univ y u} (hq : Jam y g h q) :
    4 ≤ Fintype.card ι := by
  classical
  obtain ⟨hs, i, rfl, hk⟩ := hq
  choose k hk1 hk2 using hk
  have hne (m n : Fin 3) (hmn : m ≠ n) := along_ne hu h hV hs (hk1 (along m)) hmn (hk2 (along m))
    (hk2 (along n)) (hd _ _)
  let e : Option (Fin 3) → ι := fun o => o.elim i fun m => k (along m)
  have he : Function.Injective e := by
    rintro (_ | m) (_ | n) h
    · rfl
    · exact absurd (congrArg (cluster Set.univ y u) h).symm (hk1 (along n))
    · exact absurd (congrArg (cluster Set.univ y u) h) (hk1 (along m))
    · by_contra hmn
      exact hne m n (fun e => hmn (by rw [e])) (congrArg (cluster Set.univ y u) h)
  simpa using Fintype.card_le_of_injective e he

open scoped Classical in
/-- The rank of the contracted rows in a thin layer with the exceptional labels `T`. -/
theorem thin_rank {u V g : ℝ} (hu : 0 ≤ u) (h : u ≤ V)
    (hV : 3 * (g + 4 * (Fintype.card ι * u)) ≤ V) (T : Finset ι)
    (hT : ∀ i ∉ T, mask 0 i) (hτ : ∀ i ∉ T, |(y (i, 0) : ℝ) - τ 0| ≤ V)
    (hd : ∀ i ∉ T, ∀ k ∉ T, |(y (i, 0) : ℝ) - y (k, 0)| ≤ V) (B : Finset (Cluster Set.univ y u))
    (hB : ∀ q ∈ B, Jam y g h q) :
    (Fintype.card (Cluster Set.univ y u) : ℝ) + 5/4 * #B ≤
      contractedRank Set.univ (rows mask) (offset mask τ) y u V + 9/4 * #T := by
  let f := cluster Set.univ y u
  let E : Finset (Cluster Set.univ y u) := T.image f
  have hE (i : ι) (hi : f i ∉ E) : i ∉ T := fun h => hi (mem_image_of_mem f h)
  have hgV : g ≤ V := by
    have : 0 ≤ (Fintype.card ι : ℝ) * u := by positivity
    linarith
  set S := Submodule.span ℝ (push f '' (linear (rows mask) ''
    {k | |value (rows mask) (offset mask τ) y k| ≤ V})) with hS
  have h1 := kill_rank E S fun q hq => by
    obtain ⟨i, rfl⟩ := cluster_surjective Set.univ y u q
    refine Submodule.subset_span ⟨_, ⟨.inr (0, i), ?_, rfl⟩, push_first f (hT i (hE i hq))⟩
    change |value _ _ _ _| ≤ V
    rw [value_first (hT i (hE i hq))]
    exact hτ i (hE i hq)
  have hx (q : Cluster Set.univ y u) : ∃ (i : ι) (k : Fin 3 → ι), q ∈ B \ E → f i = q ∧
      ∀ m, f (k m) ≠ q ∧ |pair (along m) (point y i - point y (k m))| ≤ g := by
    by_cases hq : q ∈ B \ E
    · obtain ⟨-, i, hi, hk⟩ := hB q (mem_sdiff.1 hq).1
      choose k hk using hk
      exact ⟨i, fun m => k (along m), fun _ => ⟨hi, fun m => hk _⟩⟩
    · obtain ⟨i, -⟩ := cluster_surjective Set.univ y u q
      exact ⟨i, fun _ => i, fun h => absurd h hq⟩
  choose i k hik using hx
  let π (q : Cluster Set.univ y u) (m : Fin 3) : Cluster Set.univ y u ⊕ Cluster Set.univ y u × Fin 3 :=
    if f (k q m) ∈ E then .inr (q, m) else .inl (f (k q m))
  let ro (q : Cluster Set.univ y u) (m : Fin 3) :
      Cluster Set.univ y u ⊕ Cluster Set.univ y u × Fin 3 → Fin 3 → ℝ :=
    widen _ (kill E (push f (linear (rows mask) (.inl (i q, k q m, along m)))))
  have hro (q : Cluster Set.univ y u) (hq : q ∈ B \ E) (m : Fin 3)
      (q' : Cluster Set.univ y u) (c : Fin 3) : ro q m (.inl q') c = if q' ∈ E then 0 else
        direction (along m) c * ((if q' = q then 1 else 0) - if q' = f (k q m) then 1 else 0) := by
    have e0 : direction (along m) 0 = 0 := by fin_cases m <;> simp [direction, integer, along]
    simp only [ro, widen, kill, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl]
    rw [push_pair, (hik q hq).1]
    by_cases h1 : q' ∈ E
    · simp [h1]
    by_cases h2 : c = 0
    · subst h2; simp [h1, e0]
    · simp [h1, h2]
  have h0 (q m r) : ro q m (.inr r) = 0 := by funext c; simp [ro, widen]
  let base : Cluster Set.univ y u ⊕ Cluster Set.univ y u × Fin 3 → Cluster Set.univ y u :=
    Sum.elim id Prod.fst
  have h2 := along_bound ((B \ E).map .inl) (fun v => π (base v)) (fun v => ro (base v))
    (fun v hv => ?_) (fun v hv m => ?_) (fun v hv m => ?_) (fun v hv m r h3 h4 => ?_)
  · have h3 : finrank ℝ (Submodule.span ℝ {w | ∃ v ∈ (B \ E).map
        (.inl : _ ↪ Cluster Set.univ y u ⊕ Cluster Set.univ y u × Fin 3), ∃ m, ro (base v) m = w}) ≤
          finrank ℝ (S.map (kill E)) := by
      refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le (widen _) _)
      rw [Submodule.span_le]
      rintro w ⟨v, hv, m, rfl⟩
      obtain ⟨q, hq, rfl⟩ := mem_map.1 hv
      refine Submodule.mem_map_of_mem (Submodule.mem_map_of_mem (Submodule.subset_span
        ⟨_, ⟨.inl (i q, k q m, along m), ?_, rfl⟩, rfl⟩))
      change |value _ _ _ _| ≤ V
      rw [value_pair]
      exact ((hik q hq).2 m).2.trans hgV
    have h4 : #E ≤ #T := card_image_le
    have h5 := card_compl_add_card E
    have h6 := card_sdiff_add_card B E
    have h7 := card_le_card (subset_union_left (s₁ := B) (s₂ := E))
    rw [card_map] at h2
    have c1 := (Nat.cast_le (α := ℝ)).2 h1
    have c3 := (Nat.cast_le (α := ℝ)).2 h3
    have c4 := (Nat.cast_le (α := ℝ)).2 h4
    have c5 := congrArg (Nat.cast (R := ℝ)) h5
    have c6 := congrArg (Nat.cast (R := ℝ)) h6
    have c7 := (Nat.cast_le (α := ℝ)).2 h7
    push_cast at c1 c5 c6
    change _ ≤ (finrank ℝ S : ℝ) + _
    linarith
  all_goals obtain ⟨q, hq, rfl⟩ := mem_map.1 hv
  · intro m n e
    by_contra hmn
    change π q m = π q n at e
    simp only [π] at e
    split_ifs at e with e1 e2 e2
    · exact hmn (Prod.mk.inj (Sum.inr.inj e)).2
    · have e3 := Sum.inl.inj e
      obtain ⟨hi, hk⟩ := hik q hq
      have hqE := (mem_sdiff.1 hq).2
      have hs := (hB q (mem_sdiff.1 hq).1).1
      rw [← hi] at hs
      exact along_ne hu h hV hs (by rw [show cluster Set.univ y u (i q) = q from hi]; exact (hk m).1)
        hmn (hk m).2 (hk n).2 (hd _ (hE _ (by rw [hi]; exact hqE)) _ (hE _ e1)) e3
  · change π q m ≠ .inl q
    simp only [π]
    split_ifs with e1
    · exact Sum.inr_ne_inl
    · exact fun e => ((hik q hq).2 m).1 (Sum.inl.inj e)
  · funext c
    change ro q m (.inl q) c = _
    rw [hro q hq, ite_eq_right (mem_sdiff.1 hq).2]
    simp [((hik q hq).2 m).1.symm]
  · change ro q m r = 0
    rcases r with q' | r
    · funext c
      rw [hro q hq]
      by_cases e1 : q' ∈ E
      · simp [e1]
      · have e2 : q' ≠ q := fun e => h3 (by rw [e]; rfl)
        have e3 : q' ≠ f (k q m) := fun e => h4 (by
          change Sum.inl q' = π q m
          simp only [π]
          rw [ite_eq_right (by rwa [← e]), e])
        simp [e1, e2, e3]
    · exact h0 q m r

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
