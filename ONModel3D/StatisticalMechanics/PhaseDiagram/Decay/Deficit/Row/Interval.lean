module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Log

/-! The pieces of an orthonormal system on disjoint intervals of positions, with
different intervals for the different vectors, satisfy Bessel's inequality up to a
logarithm of their number, slow/far.md (11). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset
open Schatten (Bessel)

variable {A C J : Type} [Fintype A] [Fintype C] [Fintype J] {v : A → C → ℝ}


/-- Two intervals do not meet. -/
def Apart (s t s' t' : ℕ) : Prop := t ≤ s ∨ t' ≤ s' ∨ t ≤ s' ∨ t' ≤ s

open scoped Classical in
/-- Each vector uses every cell at most once. -/
theorem cell_le (hv : Bessel v) (κ : C → ℕ) (P : A → J → Prop) (x : A → J → ℕ)
    (hx : ∀ α i i', P α i → P α i' → x α i = x α i' → i = i') (u : C → ℝ) :
    ∑ p : A × J, (if P p.1 p.2 then ∑ c, if κ c = x p.1 p.2 then v p.1 c * u c else 0 else 0)^2 ≤
      1^2 * ∑ c, u c ^ 2 := by
  let Y := univ.image κ
  let w : ℕ → C → ℝ := fun y c => if κ c = y then u c else 0
  have hw (α : A) (y : ℕ) : (∑ c, if κ c = y then v α c * u c else 0) = v α ⬝ᵥ w y := by
    simp [w, dotProduct]
  have h0 (y : ℕ) (hy : y ∉ Y) : w y = 0 := by
    ext c
    exact ite_eq_right fun h : κ c = y => hy (h ▸ mem_image_of_mem κ (mem_univ c))
  simp only [hw]
  rw [Fintype.sum_prod_type]
  have h1 (α : A) : ∑ i, (if P α i then v α ⬝ᵥ w (x α i) else 0)^2 ≤ ∑ y ∈ Y, (v α ⬝ᵥ w y)^2 := by
    calc _ = ∑ i with P α i ∧ x α i ∈ Y, (v α ⬝ᵥ w (x α i))^2 := by
          rw [sum_filter]
          refine sum_congr rfl fun i _ => ?_
          by_cases h2 : P α i <;> by_cases h3 : x α i ∈ Y <;> simp [h2, h3, h0 (x α i)]
      _ = ∑ y ∈ ({i | P α i ∧ x α i ∈ Y} : Finset J).image (x α), (v α ⬝ᵥ w y)^2 := by
          rw [sum_image]
          intro i hi i' hi' h
          simp only [coe_filter, Set.mem_ofPred_eq] at hi hi'
          exact hx α i i' hi.2.1 hi'.2.1 h
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun i hi =>
          (mem_filter.mp hi).2.2) fun _ _ _ => sq_nonneg _
  refine (sum_le_sum fun α _ => h1 α).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun y _ => hv (w y)).trans (le_of_eq ?_)
  simp only [dot_self, w]
  rw [sum_comm, one_pow, one_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_eq_single (κ c)]
  · simp
  · intro y _ hy
    simp [hy.symm]
  · intro h; exact absurd (mem_image_of_mem κ (mem_univ c)) h

theorem interval_label (hv : Bessel v) (L : ℕ) {κ : C → ℕ} {s t : A → J → ℕ}
    (hκ : ∀ c, κ c < 2^L) (ht : ∀ α i, t α i ≤ 2^L)
    (hd : ∀ α i i', i ≠ i' → Apart (s α i) (t α i) (s α i') (t α i')) (u : C → ℝ) :
    ∑ p : A × J, (∑ c, if s p.1 p.2 ≤ κ c ∧ κ c < t p.1 p.2 then v p.1 c * u c else 0)^2 ≤
      (2*L+1)^2 * ∑ c, u c ^ 2 := by
  have hu : 0 ≤ ∑ c, u c ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  induction L generalizing κ s t with
  | zero =>
    have h := cell_le hv κ (fun α i => s α i < t α i) (fun _ _ => 0) (fun α i i' h h' _ => by
      by_contra hne
      have := ht α i
      have := ht α i'
      obtain h1 | h1 | h1 | h1 := hd α i i' hne <;> omega) u
    refine le_trans (le_of_eq (sum_congr rfl fun p _ => ?_)) (h.trans (by simp))
    congr 1
    have := ht p.1 p.2
    split_ifs with h1
    · refine sum_congr rfl fun c _ => ?_
      have := hκ c
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    · exact sum_eq_zero fun c _ => ite_eq_right (by omega)
  | succ L ih =>
    have h1 := ih (κ := fun c => κ c/2) (s := fun α i => (s α i + 1)/2) (t := fun α i => t α i/2)
      (fun c => by have := hκ c; omega) (fun α i => by have := ht α i; omega) (fun α i i' hne => by
        obtain h | h | h | h := hd α i i' hne
        · exact .inl (by omega)
        · exact .inr (.inl (by omega))
        · exact .inr (.inr (.inl (by omega)))
        · exact .inr (.inr (.inr (by omega))))
    have h2 := cell_le hv κ (fun α i => s α i % 2 = 1 ∧ s α i < t α i) s (fun α i i' h h' he => by
      by_contra hne
      obtain h1 | h1 | h1 | h1 := hd α i i' hne <;> omega) u
    have h3 := cell_le hv κ (fun α i => t α i % 2 = 1 ∧ s α i < t α i) (fun α i => t α i - 1)
      (fun α i i' h h' he => by
        by_contra hne
        obtain h1 | h1 | h1 | h1 := hd α i i' hne <;> omega) u
    have h4 (x : ℝ) : x^2 * ∑ c, u c ^ 2 = (x * √(∑ c, u c ^ 2))^2 := by
      rw [mul_pow, Real.sq_sqrt hu]
    rw [h4] at h1 h2 h3 ⊢
    have h5 := add_sq_sum_le (by positivity) (by positivity) h1
      (add_sq_sum_le (by positivity) (by positivity) h2 h3)
    refine le_trans (le_of_eq (sum_congr rfl fun p _ => ?_)) (h5.trans (le_of_eq ?_))
    · congr 1
      have h6 (P : Prop) [Decidable P] (f : C → ℝ) : (if P then ∑ c, f c else 0) =
          ∑ c, if P then f c else 0 := by split_ifs <;> simp
      rw [h6, h6, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      by_cases h : s p.1 p.2 ≤ κ c ∧ κ c < t p.1 p.2
      · rw [ite_eq_left h]
        by_cases h7 : (s p.1 p.2 + 1)/2 ≤ κ c/2 ∧ κ c/2 < t p.1 p.2/2
        · rw [ite_eq_left h7]
          by_cases h8 : s p.1 p.2 % 2 = 1 ∧ κ c = s p.1 p.2
          · omega
          · by_cases h9 : t p.1 p.2 % 2 = 1 ∧ κ c = t p.1 p.2 - 1
            · omega
            · split_ifs <;> first | omega | simp
        · rw [ite_eq_right h7]
          split_ifs <;> first | omega | simp
      · rw [ite_eq_right h]
        split_ifs <;> first | omega | simp
    · push_cast; ring

open scoped Classical in
/-- The pieces of the vectors `v α` on the level sets of monotone functions of the ends. -/
theorem interval_op (hv : Bessel v) {e : C → ℕ} {q : A → ℕ → ℕ} (hq : ∀ α, Monotone (q α))
    {y : J → ℕ} (hy : Function.Injective y) {A₀ : Finset (A × J)}
    (h0 : ∀ p ∉ A₀, ∀ c, q p.1 (e c) = y p.2 → v p.1 c = 0) {L : ℕ} (hL : 2 * #A₀ < 2^L) :
    Op (Matrix.of fun (c : C) (p : A × J) => if q p.1 (e c) = y p.2 then v p.1 c else 0)
      ((2*L+1)^2) := by
  suffices h : Op (Matrix.of fun (c : C) (p : A × J) =>
      if q p.1 (e c) = y p.2 then v p.1 c else 0)ᵀ ((2*L+1)^2) by
    simpa using h.transpose (by positivity)
  intro u
  let Y : A × J → Finset C := fun p => {c | q p.1 (e c) = y p.2}
  have hY (p : A × J) (hp : (Y p).Nonempty) : ∃ lo hi : ℕ, (∃ c ∈ Y p, e c = lo) ∧
      (∃ c ∈ Y p, e c + 1 = hi) ∧ ∀ c, c ∈ Y p ↔ lo ≤ e c ∧ e c < hi := by
    obtain ⟨c₁,h₁,m₁⟩ := exists_min_image _ e hp
    obtain ⟨c₂,h₂,m₂⟩ := exists_max_image _ e hp
    refine ⟨e c₁, e c₂+1, ⟨c₁,h₁,rfl⟩, ⟨c₂,h₂,rfl⟩, fun c => ⟨fun h =>
      ⟨m₁ c h, Nat.lt_succ_of_le (m₂ c h)⟩, fun h => ?_⟩⟩
    simp only [Y, mem_filter, mem_univ, true_and] at h₁ h₂ ⊢
    exact le_antisymm (h₂ ▸ hq _ (Nat.le_of_lt_succ h.2)) (h₁ ▸ hq _ h.1)
  choose! lo hi hlo hhi hiff using hY
  let S := A₀.image lo ∪ A₀.image hi
  have hS : #S < 2^L := by
    have h1 : #S ≤ _ := card_union_le (A₀.image lo) (A₀.image hi)
    have h2 := card_image_le (s := A₀) (f := lo)
    have h3 := card_image_le (s := A₀) (f := hi)
    omega
  let G : A × J → Prop := fun p => p ∈ A₀ ∧ (Y p).Nonempty
  have h1 := interval_label hv L (κ := fun c => rank S (e c))
    (s := fun α i => if G (α,i) then rank S (lo (α,i)) else 0)
    (t := fun α i => if G (α,i) then rank S (hi (α,i)) else 0)
    (fun c => (rank_le S _).trans_lt hS)
    (fun α i => by split_ifs; exacts [(rank_le S _).trans hS.le, Nat.zero_le _])
    (fun α i i' hne => by
      by_cases g : G (α,i)
      · by_cases g' : G (α,i')
        · simp only [ite_eq_left g, ite_eq_left g']
          obtain ⟨a,ha,ha'⟩ := hlo _ g.2
          obtain ⟨b,hb,hb'⟩ := hhi _ g.2
          obtain ⟨a',ka,ka'⟩ := hlo _ g'.2
          obtain ⟨b',kb,kb'⟩ := hhi _ g'.2
          simp only [Y, mem_filter, mem_univ, true_and] at ha hb ka kb
          obtain h | h := lt_or_gt_of_ne (fun h => hne (hy h) : y i ≠ y i')
          · refine .inr (.inr (.inl (rank_mono S ?_)))
            by_contra! h2
            have := hq α (show e a' ≤ e b by omega)
            omega
          · refine .inr (.inr (.inr (rank_mono S ?_)))
            by_contra! h2
            have := hq α (show e a ≤ e b' by omega)
            omega
        · exact .inr (.inl (by simp [g']))
      · exact .inl (by simp [g])) u
  refine le_trans (le_of_eq (sum_congr rfl fun p _ => ?_)) h1
  congr 1
  rw [mulVec, dotProduct]
  refine sum_congr rfl fun c _ => ?_
  rw [transpose_apply, of_apply]
  by_cases g : G p
  · have hl : lo p ∈ S := mem_union_left _ (mem_image_of_mem lo g.1)
    have hh : hi p ∈ S := mem_union_right _ (mem_image_of_mem hi g.1)
    have h2 : q p.1 (e c) = y p.2 ↔ rank S (lo p) ≤ rank S (e c) ∧ rank S (e c) < rank S (hi p) := by
      rw [← lt_iff_rank hh, ← not_lt, ← lt_iff_rank hl, not_lt, ← hiff p g.2]
      simp [Y]
    simp only [Prod.mk.eta, ite_eq_left g, h2, ite_mul, zero_mul]
  · simp only [Prod.mk.eta, ite_eq_right g, Nat.not_lt_zero, and_false, ite_false]
    by_cases h2 : q p.1 (e c) = y p.2
    · have h3 : p ∉ A₀ := fun h => g ⟨h, c, by simpa [Y] using h2⟩
      simp [h0 p h3 c h2]
    · simp [h2]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
