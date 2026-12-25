module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity.Pure
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity.Moments

/-! The comparison of a field with the zero field on the slots of a quadratic form,
plateau/affinity.md (2) before the passage to the actual times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity

open Finset Function Filter FixedCenter.Large.Wick Stiffness.Predict
open scoped Topology


variable {τ κ : Type} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  {β : τ → ℝ} {e : κ → ℝ} {C : τ → τ → ℝ} {t : ℝ} {r : Finset τ → ℝ}

/-- The means of the two copies of the slots, the second one without field. -/
def means (β : τ → ℝ) (e : κ → ℝ) (t : ℝ) : τ ⊕ τ → κ → ℝ :=
  Sum.elim (field β e t) (field β e 0)

/-- Both copies of the slots in the same direction. -/
def twice (L : List (τ → ℝ)) : List (τ ⊕ τ → ℝ) := L.map fun y s => y (base s)

omit [Fintype τ] [DecidableEq τ] in
theorem blend_twice (L : List (τ → ℝ)) (s s' : τ ⊕ τ) :
    blend (twice L) s s' = blend L (base s) (base s') := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    simp only [twice, List.map_cons, blend] at ih ⊢
    rw [ih]

omit [DecidableEq κ] in
theorem pairing_embed (hC : ∀ a a', C a a' = C a' a) {C₂ : τ ⊕ τ → τ ⊕ τ → ℝ}
    (hC₂ : ∀ s s', C₂ s s' = C (base s) (base s')) {b₂ : τ ⊕ τ → κ → ℝ} {b : τ → κ → ℝ}
    (f : τ ↪ τ ⊕ τ) (hf : ∀ a, base (f a) = a) (hb : ∀ a, b₂ (f a) = b a)
    (σ : τ ⊕ τ → κ → ℤˣ) (T T' : Finset τ) :
    pairing univ (fun _ _ => 0) b₂ C₂ σ ((T.map f).disjSum (T'.map f)) =
      pairing univ (fun _ _ => 0) b C (fun a => σ (f a)) (T.disjSum T') := by
  have h1 : (T.map f).disjSum (T'.map f) = (T.disjSum T').map (f.sumMap f) := by
    ext x
    rcases x with x | x <;> simp [Embedding.sumMap]
  have hr (a : τ) : reading univ (fun _ _ => (0:ℝ)) σ (f a) =
      reading univ (fun _ _ => (0:ℝ)) (fun a => σ (f a)) a := by simp [reading]
  rw [h1, pairing, double, matching_embed]
  · refine matching_congr (fun s _ => ?_) fun s _ s' _ _ => ?_
    · rcases s with s | s <;> simp [Embedding.sumMap, base, Stiffness.Predict.read, hr, hb]
    · rcases s with s | s <;> rcases s' with s' | s' <;>
        simp [Embedding.sumMap, base, hr, hC₂, show ∀ a, Sum.elim id id (f a) = a from hf]
  · intro x y
    simp only [hC₂, hC (base (base x)), mul_comm (reading univ _ σ (base x) _)]

/-- The comparison for a finite sum of nonnegative rank-one matrices. -/
theorem square_blend_le (hβ : ∀ a, 0 ≤ β a) (he : ∑ k, e k ^ 2 = 1) {L : List (τ → ℝ)}
    (hL : ∀ y ∈ L, ∀ a, 0 ≤ y a) (ht : 0 < t) (hr : ∀ T, 0 < r T)
    (h0 : 0 < square β e (blend L) 0 univ) (h1 : 0 < square β e (blend L) t univ) :
    √(square β e (blend L) 0 univ / square β e (blend L) t univ) *
        paths (fun a a' => 2 * blend L a a') β (square β e (blend L) t) univ ≤
      paths (fun a a' => 2 * blend L a a') β (fun T =>
        (r T * square β e (blend L) t T + (r T)⁻¹ * square β e (blend L) 0 T) / 2) univ := by
  let C := blend L
  have hC (a a') : C a a' = C a' a := blend_comm L a a'
  let q : τ → τ → ℝ := fun a a' => 2 * C a a'
  have hq0 (a a') : 0 ≤ q a a' := mul_nonneg zero_le_two (blend_nonneg hL a a')
  set m₀ := square β e C 0 univ
  set m₁ := square β e C t univ
  let c := √(m₀ / m₁)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos h0 h1)
  have hcc : c * c = m₀ / m₁ := Real.mul_self_sqrt (div_pos h0 h1).le
  let u₀ : τ ⊕ τ → κ → ℝ := fun _ _ => 0
  let u₀' : τ → κ → ℝ := fun _ _ => 0
  have : Nonempty κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at he
  let p : Family τ κ := state (reading univ u₀) (fun a k => (means β e t a k : ℂ)) (fun _ _ _ _ => 0)
    (cross (reading univ u₀) (twice L))
  have hp (σ : τ ⊕ τ → κ → ℤˣ) (X) :
      (p σ X).re = pairing univ u₀ (means β e t) (blend (twice L)) σ X := by
    simp only [p, state_real, Complex.ofReal_re]
  have m1 (T : Finset τ) : mass Embedding.inl T p = square β e C t T := by
    rw [mass_apply]
    refine Eq.trans ?_ (avg_inl fun α : τ → κ → ℤˣ =>
      pairing univ u₀' (field β e t) C α (T.disjSum T))
    refine congrArg avg (funext fun σ => ?_)
    rw [hp]
    exact pairing_embed hC (blend_twice L) Embedding.inl (fun _ => rfl) (fun _ => rfl) σ T T
  have m0 (T : Finset τ) : mass Embedding.inr T p = square β e C 0 T := by
    rw [mass_apply]
    refine Eq.trans ?_ (avg_inr fun α : τ → κ → ℤˣ =>
      pairing univ u₀' (field β e 0) C α (T.disjSum T))
    refine congrArg avg (funext fun σ => ?_)
    rw [hp]
    exact pairing_embed hC (blend_twice L) Embedding.inr (fun _ => rfl) (fun _ => rfl) σ T T
  have hins (k : τ) : insert k (univ.erase k) = (univ : Finset τ) := insert_erase (mem_univ k)
  have hl (s : ℝ) : (avg fun α : τ → κ → ℤˣ => ∑ k, β k * dot e (sign (α k)) *
      pairing univ (fun _ _ => 0) (field β e s) C α ((univ : Finset τ).disjSum (univ.erase k))) =
      s * paths q β (square β e C s) univ := by
    rw [avg_sum, paths, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have h2 := along_route (β := β) (s := s) hC he _ (univ.erase k) rfl k (notMem_erase k _)
    rw [along, hins] at h2
    simp only [mul_assoc, avg_const_mul]
    rw [h2]
    ring
  have l1 : lead Embedding.inl β e p = t * paths q β (square β e C t) univ := by
    rw [lead_apply, ← hl]
    refine Eq.trans ?_ (avg_inl fun α : τ → κ → ℤˣ => ∑ k, β k * dot e (sign (α k)) *
      pairing univ u₀' (field β e t) C α ((univ : Finset τ).disjSum (univ.erase k)))
    refine congrArg avg (funext fun σ => sum_congr rfl fun k _ => ?_)
    rw [hp]
    exact congrArg (_ * ·) (pairing_embed hC (blend_twice L) Embedding.inl (fun _ => rfl)
      (fun _ => rfl) σ univ (univ.erase k))
  have l0 : lead Embedding.inr β e p = 0 := by
    rw [lead_apply, ← zero_mul (paths q β (square β e C 0) univ), ← hl]
    refine Eq.trans ?_ (avg_inr fun α : τ → κ → ℤˣ => ∑ k, β k * dot e (sign (α k)) *
      pairing univ u₀' (field β e 0) C α ((univ : Finset τ).disjSum (univ.erase k)))
    refine congrArg avg (funext fun σ => sum_congr rfl fun k _ => ?_)
    rw [hp]
    exact congrArg (_ * ·) (pairing_embed hC (blend_twice L) Embedding.inr (fun _ => rfl)
      (fun _ => rfl) σ univ (univ.erase k))
  obtain ⟨c₁, hc₁, b₁⟩ := exists_linear_bound (excess₂ (κ := κ) q β e r c t)
  obtain ⟨c₂, hc₂, b₂⟩ := exists_linear_bound (defect₂ (τ := τ) (κ := κ) c)
  have hmax (B x : ℝ) (y z : ℝ) (hx : |x| ≤ y * B) (hB : 0 ≤ B) (hyz : y ≤ z) : |x| ≤ z * B :=
    hx.trans (mul_le_mul_of_nonneg_right hyz hB)
  have key := nonpos_of_pure (S := univ) (u := u₀) (IsTwin β e t) (fun y => ∀ a, y (.inl a) = y (.inr a))
    (fun y hy f g s b D h => h.step hy f g s) (fun _ _ => by simp [u₀]) (fun _ => by simp [u₀])
    (excess₂ q β e r c t) (defect₂ c) (add_nonneg hc₁ hc₂)
    (fun p B h => hmax _ _ _ _ (b₁ p B h) ((norm_nonneg _).trans (h (fun _ _ => 1) ∅)) (by linarith))
    (fun p B h => hmax _ _ _ _ (b₂ p B h) ((norm_nonneg _).trans (h (fun _ _ => 1) ∅)) (by linarith))
    (L := twice L) (fun y hy a => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact hL z hz _) (fun y hy m a => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      rfl) (fun K hK => by
      have h2 := excess_pure_le hβ he ht.le hc hr hq0 hK u₀
      simpa only [blend_twice] using h2)
    (fun a k => (means β e t a k : ℂ)) ⟨fun a k => by simp [means, field], fun _ _ _ _ => rfl⟩ (by
      change c * mass Embedding.inl univ p - c⁻¹ * mass Embedding.inr univ p = 0
      rw [m1, m0]
      change c * m₁ - c⁻¹ * m₀ = 0
      have h3 : c * (c * m₁) = m₀ := by rw [← mul_assoc, hcc, div_mul_cancel₀ _ h1.ne']
      rw [← h3]
      field_simp
      ring)
  change c * lead Embedding.inl β e p - c⁻¹ * lead Embedding.inr β e p -
    t * paths q β (fun T => r T / 2 * mass Embedding.inl T p + (r T)⁻¹ / 2 * mass Embedding.inr T p)
      univ ≤ 0 at key
  simp only [l1, l0, m1, m0, mul_zero, sub_zero] at key
  have h4 : (fun T => (r T * square β e C t T + (r T)⁻¹ * square β e C 0 T) / 2) =
      fun T => r T / 2 * square β e C t T + (r T)⁻¹ / 2 * square β e C 0 T := by
    funext T
    ring
  change c * paths q β (square β e C t) univ ≤ paths q β (fun T =>
    (r T * square β e C t T + (r T)⁻¹ * square β e C 0 T) / 2) univ
  rw [h4]
  refine le_of_mul_le_mul_left ?_ ht
  linarith

omit [Fintype τ] in
theorem tendsto_route {α : Type*} {l : Filter α} {C' : α → τ → τ → ℝ} {φ' : α → Finset τ → ℝ}
    {φ : Finset τ → ℝ} (hC : ∀ a b, Tendsto (fun n => C' n a b) l (𝓝 (C a b)))
    (hφ : ∀ T, Tendsto (fun n => φ' n T) l (𝓝 (φ T))) : ∀ (n : ℕ) (T : Finset τ), T.card = n → ∀ k,
      Tendsto (fun n => route (C' n) β (φ' n) k T) l (𝓝 (route C β φ k T)) := by
  intro n
  induction n with
  | zero =>
    intro T hT k
    obtain rfl := card_eq_zero.mp hT
    simp only [route_eq _ _ _ _ ∅, sum_empty, add_zero]
    exact (hφ ∅).const_mul _
  | succ n ih =>
    intro T hT k
    simp only [route_eq _ _ _ _ T]
    exact ((hφ T).const_mul _).add (tendsto_finsetSum _ fun j hj => (hC k j).mul
      (ih _ (by rw [card_erase_of_mem hj, hT, Nat.add_sub_cancel]) j))

omit [Fintype τ] in
theorem tendsto_paths {α : Type*} {l : Filter α} {C' : α → τ → τ → ℝ} {φ' : α → Finset τ → ℝ}
    {φ : Finset τ → ℝ} (hC : ∀ a b, Tendsto (fun n => C' n a b) l (𝓝 (C a b)))
    (hφ : ∀ T, Tendsto (fun n => φ' n T) l (𝓝 (φ T))) (T : Finset τ) :
    Tendsto (fun n => paths (C' n) β (φ' n) T) l (𝓝 (paths C β φ T)) :=
  tendsto_finsetSum _ fun k _ => (tendsto_route hC hφ _ _ rfl k).const_mul _

/-- The comparison of the field `t` with the zero field, with arbitrary weights `r` in the
place of the geometric means, for a limit of sums of nonnegative rank-one matrices. -/
theorem square_le (hβ : ∀ a, 0 ≤ β a) (he : ∑ k, e k ^ 2 = 1) {L : ℕ → List (τ → ℝ)}
    (hL : ∀ n, ∀ y ∈ L n, ∀ a, 0 ≤ y a)
    (hC : ∀ a a', Tendsto (fun n => blend (L n) a a') atTop (𝓝 (C a a'))) (ht : 0 < t)
    (hr : ∀ T, 0 < r T) (h0 : 0 < square β e C 0 univ) (h1 : 0 < square β e C t univ) :
    √(square β e C 0 univ / square β e C t univ) *
        paths (fun a a' => 2 * C a a') β (square β e C t) univ ≤
      paths (fun a a' => 2 * C a a') β (fun T =>
        (r T * square β e C t T + (r T)⁻¹ * square β e C 0 T) / 2) univ := by
  have hd (s : ℝ) (T : Finset τ) : Tendsto (fun n => square β e (blend (L n)) s T) atTop
      (𝓝 (square β e C s T)) := tendsto_moments hC _
  have hq (a a') : Tendsto (fun n => 2 * blend (L n) a a') atTop (𝓝 (2 * C a a')) :=
    (hC a a').const_mul 2
  refine le_of_tendsto_of_tendsto ((((hd 0 _).div (hd t _) h1.ne').sqrt).mul
    (tendsto_paths hq (hd t) univ)) (tendsto_paths hq (fun T =>
      (((hd t T).const_mul (r T)).add ((hd 0 T).const_mul (r T)⁻¹)).div_const 2) univ) ?_
  filter_upwards [(hd 0 univ).eventually (lt_mem_nhds h0), (hd t univ).eventually (lt_mem_nhds h1)]
    with n hn0 hn1
  exact square_blend_le hβ he (hL n) ht hr hn0 hn1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity
end
