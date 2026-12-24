module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Window
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The ten rays which leave the two ends of a bond without crossing it. They
are disjoint, so a nonnegative cost with a bounded sum in a box is small on one
of them together with its end, continuity/span.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {i v : Site} {j : Fin 3} {L l r : ℕ} {t : Site → ℝ} {M : ℝ}

/-- The two ends of a bond. -/
def tip (v : Site) (j : Fin 3) (s : Bool) : Site := if s then v + Pi.single j 1 else v

/-- The five directions at an end which do not cross the bond. -/
def away (j : Fin 3) (s : Bool) : Finset (Fin 3 × Bool) := Finset.univ.erase (j, !s)

theorem card_away (j : Fin 3) (s : Bool) : (away j s).card = 5 := by
  rw [away, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

/-- The cost of the sites of a ray beyond its start. -/
def toll (t : Site → ℝ) (L : ℕ) (v : Site) (d : Fin 3 × Bool) : ℝ :=
  ∑ k ∈ Finset.Icc 1 L, t (v + k • step d)

theorem toll_nonneg (ht : ∀ z, 0 ≤ t z) (v : Site) (d : Fin 3 × Bool) : 0 ≤ toll t L v d :=
  Finset.sum_nonneg fun _ _ => ht _

theorem tip_apply (v : Site) (j : Fin 3) (s : Bool) (m : Fin 3) :
    tip v j s m = v m + if m = j then (if s then 1 else 0) else 0 := by
  cases s
  · simp [tip]
  · by_cases h : m = j
    · subst h
      simp [tip]
    · simp [tip, h]

private theorem fork_side {s s' : Bool} {d d' : Fin 3 × Bool} {k k' : ℕ} (hk : 1 ≤ k)
    (hd : d.1 ≠ j) (h : tip v j s + k • step d = tip v j s' + k' • step d') :
    s = s' ∧ d = d' ∧ k = k' := by
  have h1 := congrFun h d.1
  have h2 := congrFun h j
  simp only [along_apply, tip_apply, hd, ite_true, ite_false, add_zero] at h1
  rcases d with ⟨m, b⟩
  rcases d' with ⟨m', b'⟩
  dsimp only at h1 hd
  have hm : m = m' := by
    by_contra hm
    simp only [hm, ite_false] at h1
    cases b <;> simp only [way] at h1 <;> simp at h1 <;> omega
  subst hm
  simp only [along_apply, tip_apply, ite_true, Ne.symm hd, ite_false, add_zero] at h1 h2
  have hs : s = s' := by cases s <;> cases s' <;> simp at h2 ⊢
  cases b <;> cases b' <;> simp [way] at h1 ⊢ <;> first | exact ⟨hs, by omega⟩ | omega

/-- Different rays do not meet. -/
theorem fork_injective {s s' : Bool} {d d' : Fin 3 × Bool} {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (hd : d ∈ away j s) (hd' : d' ∈ away j s')
    (h : tip v j s + k • step d = tip v j s' + k' • step d') : s = s' ∧ d = d' ∧ k = k' := by
  by_cases h1 : d.1 = j
  · by_cases h2 : d'.1 = j
    · have h3 := congrFun h j
      simp only [along_apply, tip_apply, h1, h2, ite_true] at h3
      rcases d with ⟨m, b⟩
      rcases d' with ⟨m', b'⟩
      dsimp only at h1 h2
      subst h1 h2
      have h4 : b ≠ !s := fun e => (Finset.mem_erase.mp hd).1 (by rw [e])
      have h5 : b' ≠ !s' := fun e => (Finset.mem_erase.mp hd').1 (by rw [e])
      cases s <;> cases s' <;> cases b <;> cases b' <;> simp [way] at h3 h4 h5 ⊢ <;> omega
    · obtain ⟨a, b, c⟩ := fork_side hk' h2 h.symm
      exact ⟨a.symm, b.symm, c.symm⟩
  · exact fork_side hk h1 h

/-- No ray meets an end of the bond. -/
theorem fork_ends {s s' : Bool} {d : Fin 3 × Bool} {k : ℕ} (hk : 1 ≤ k) (hd : d ∈ away j s) :
    tip v j s + k • step d ≠ tip v j s' := by
  intro h
  rcases d with ⟨m, b⟩
  by_cases h1 : m = j
  · subst h1
    have h3 := congrFun h m
    have h4 : b ≠ !s := fun e => (Finset.mem_erase.mp hd).1 (by rw [e])
    simp only [along_apply, tip_apply, ite_true] at h3
    cases s <;> cases s' <;> cases b <;> simp [way] at h3 h4 <;> omega
  · have h3 := congrFun h m
    simp only [along_apply, tip_apply, ite_true, h1, ite_false, add_zero] at h3
    cases b <;> simp [way] at h3 <;> omega

/-- The two ends and the ten rays are disjoint parts of a box. -/
theorem fork_sum (ht : ∀ z, 0 ≤ t z) (hv : ∀ s, tip v j s ∈ move i (box l)) (hr : l + L ≤ r) :
    ∑ s : Bool, (t (tip v j s) + ∑ d ∈ away j s, toll t L (tip v j s) d) ≤
      ∑ z ∈ move i (box r), t z := by
  classical
  let P : Finset (Σ _ : Bool, (Fin 3 × Bool) × ℕ) :=
    Finset.univ.sigma fun s => away j s ×ˢ Finset.Icc 1 L
  let f (q : Σ _ : Bool, (Fin 3 × Bool) × ℕ) : Site := tip v j q.1 + q.2.2 • step q.2.1
  have hP {q} (hq : q ∈ P) : q.2.1 ∈ away j q.1 ∧ 1 ≤ q.2.2 ∧ q.2.2 ≤ L := by
    obtain ⟨-, h2⟩ := Finset.mem_sigma.mp hq
    obtain ⟨h3, h4⟩ := Finset.mem_product.mp h2
    exact ⟨h3, Finset.mem_Icc.mp h4⟩
  have hf : Set.InjOn f P := by
    rintro ⟨s, d, k⟩ hq ⟨s', d', k'⟩ hq' h
    obtain ⟨h1, h2, -⟩ := hP hq
    obtain ⟨h1', h2', -⟩ := hP hq'
    obtain ⟨rfl, rfl, rfl⟩ := fork_injective h2 h2' h1 h1' h
    rfl
  have he : Function.Injective (tip v j) := by
    intro s s' h
    have h1 := congrFun h j
    simp only [tip_apply, ite_true] at h1
    cases s <;> cases s' <;> simp at h1 ⊢
  have hd : Disjoint (Finset.univ.image (tip v j)) (P.image f) := by
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨s', -, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨q, hq, h⟩ := Finset.mem_image.mp hz'
    exact fork_ends (hP hq).2.1 (hP hq).1 h
  have hs : Finset.univ.image (tip v j) ∪ P.image f ⊆ move i (box r) := by
    refine Finset.union_subset (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hz
      exact window_mono (by omega) (hv s)
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
      exact along_mem (hv q.1) (by have := (hP hq).2.2; omega) _
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hs fun z _ _ => ht z)
  rw [Finset.sum_union hd, Finset.sum_image fun _ _ _ _ h => he h, Finset.sum_image hf,
    Finset.sum_add_distrib, Finset.sum_sigma]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  rw [Finset.sum_product]
  rfl

/-- One of the ten rays is cheap together with its end. -/
theorem exists_fork (ht : ∀ z, 0 ≤ t z) (hv : ∀ s, tip v j s ∈ move i (box l)) (hr : l + L ≤ r)
    (hM : ∑ z ∈ move i (box r), t z ≤ M) :
    ∃ s d, t (tip v j s) + 2 * toll t L (tip v j s) d ≤ M / 2 := by
  by_contra hn
  push Not at hn
  have h1 := (fork_sum ht hv hr).trans hM
  have h2 (s : Bool) : 5 * (M / 2) < 5 * t (tip v j s) + 2 * ∑ d ∈ away j s, toll t L (tip v j s) d := by
    have hne : (away j s).Nonempty := Finset.card_pos.mp (by rw [card_away]; norm_num)
    have h3 := Finset.sum_lt_sum_of_nonempty hne fun d _ => hn s d
    simp only [Finset.sum_const, card_away, nsmul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at h3
    exact_mod_cast h3
  have h4 (s : Bool) : 0 ≤ ∑ d ∈ away j s, toll t L (tip v j s) d :=
    Finset.sum_nonneg fun d _ => toll_nonneg ht _ _
  simp only [Fintype.sum_bool] at h1
  linarith only [h1, h2 true, h2 false, h4 true, h4 false]

/-- One ray from a site is cheap without the site. -/
theorem exists_leg (ht : ∀ z, 0 ≤ t z) (hr : 1 + L ≤ r)
    (hM : ∑ z ∈ move i (box r), t z ≤ M) : ∃ d, toll t L i d ≤ M / 5 := by
  by_contra hn
  push Not at hn
  have hv (s : Bool) : tip i 0 s ∈ move i (box 1) := by
    cases s
    · exact self_mem_window
    · have h := along_mem (k := 1) (r := 1) (self_mem_window (i := i) (r := 0)) (by omega) (0, true)
      rwa [one_smul] at h
  have h1 := (fork_sum ht hv hr).trans hM
  have h2 : 5 * (M / 5) < ∑ d ∈ away 0 false, toll t L (tip i 0 false) d := by
    have hne : (away 0 false).Nonempty := Finset.card_pos.mp (by rw [card_away]; norm_num)
    have h3 := Finset.sum_lt_sum_of_nonempty hne fun d _ => hn d
    simp only [Finset.sum_const, card_away, nsmul_eq_mul] at h3
    exact_mod_cast h3
  have h4 : 0 ≤ ∑ d ∈ away 0 true, toll t L (tip i 0 true) d :=
    Finset.sum_nonneg fun d _ => toll_nonneg ht _ _
  simp only [Fintype.sum_bool] at h1
  linarith only [h1, h2, h4, ht (tip i 0 true), ht (tip i 0 false)]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
