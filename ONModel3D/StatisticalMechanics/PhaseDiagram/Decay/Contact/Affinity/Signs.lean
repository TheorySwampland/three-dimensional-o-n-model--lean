module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity.Pointwise
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Reading

/-! The comparison of two fields for a pure vector state read in random signs. The sign
vectors play the part of the colors of plateau/affinity.md (5), so the sizes of the
tensors are averages of squares of the scalar readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity

open Finset FixedCenter.Large.Wick Stiffness.Predict
open scoped ComplexConjugate


section Scale

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {Q : ι → ι → κ → κ → ℂ}
  {x : ι → κ → ℂ}

omit [Fintype ι] [Fintype κ] in
theorem tensor_scale (hQ : ∀ i j c d, Q i j c d = Q j i d c) (r : ℂ) : ∀ (n : ℕ) (T : Finset ι),
    T.card = n → ∀ α, tensor (fun i j c d => r ^ 2 * Q i j c d) (fun k c => r * x k c) T α =
      r ^ T.card * tensor Q x T α := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hT α
    rcases T.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · simp [tensor, matching_empty]
    obtain ⟨S, hkS, rfl⟩ : ∃ S, k ∉ S ∧ insert k S = T := ⟨T.erase k, notMem_erase k T, insert_erase hk⟩
    have hS : S.card < n := by rw [← hT, card_insert_of_notMem hkS]; exact Nat.lt_succ_self _
    rw [tensor_insert (fun i j c d => by rw [hQ]) hkS, tensor_insert hQ hkS, ih _ hS S rfl,
      card_insert_of_notMem hkS, mul_add, mul_sum]
    congr 1
    · ring
    · refine sum_congr rfl fun j hj => ?_
      have h1 : (S.erase j).card + 1 = S.card := card_erase_add_one hj
      rw [ih _ ((card_erase_lt_of_mem hj).trans hS) _ rfl, ← h1]
      ring

end Scale

variable {τ κ : Type} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]

/-- The scalar reading of the tensor of a set of slots in sign vectors. -/
def value (β : τ → κ → ℂ) (D : τ → τ → κ → κ → ℂ) (T : Finset τ) (α : τ → κ → ℤˣ) : ℂ :=
  polynomial β D T fun a k => sign (α a) k

/-- The derivative of the full reading when the means move along `u a * e`. -/
def change (β : τ → κ → ℂ) (D : τ → τ → κ → κ → ℂ) (u : τ → ℝ) (e : κ → ℝ) (α : τ → κ → ℤˣ) : ℂ :=
  ∑ k, ((u k * dot e (sign (α k)) : ℝ) : ℂ) * value β D (univ.erase k) α

/-- The mean square of the reading. -/
def energy (β : τ → κ → ℂ) (D : τ → τ → κ → κ → ℂ) (T : Finset τ) : ℝ :=
  avg fun α => ‖value β D T α‖ ^ 2

/-- The mean of the reading against its derivative. -/
def work (β : τ → κ → ℂ) (D : τ → τ → κ → κ → ℂ) (u : τ → ℝ) (e : κ → ℝ) : ℝ :=
  avg fun α => (conj (value β D univ α) * change β D u e α).re

theorem energy_nonneg (β : τ → κ → ℂ) (D : τ → τ → κ → κ → ℂ) (T : Finset τ) : 0 ≤ energy β D T :=
  avg_nonneg fun _ => sq_nonneg _

theorem spin_le {β β' : τ → κ → ℂ} {D : τ → τ → κ → κ → ℂ} {q : τ → τ → ℝ} {u : τ → ℝ} {e : κ → ℝ}
    {t : ℝ} (hD : ∀ a b k l, D a b k l = D b a l k) (hq0 : ∀ a b, 0 ≤ q a b)
    (hq : ∀ a b, a ≠ b → avg (fun s : κ → ℤˣ => avg fun s' : κ → ℤˣ =>
      ‖∑ k, ∑ l, (sign s k : ℂ) * sign s' l * D a b k l‖ ^ 2) ≤ q a b ^ 2)
    (hu : ∀ a, 0 ≤ u a) (he : ∑ k, e k ^ 2 = 1) (ht : 0 ≤ t)
    (hb : ∀ a k, β a k - β' a k = ((t * u a * e k : ℝ) : ℂ)) :
    energy β' D univ * work β D u e - energy β D univ * work β' D u e ≤
      √(energy β D univ) * √(energy β' D univ) *
        (t * paths q u (fun T => √(energy β D T * energy β' D T)) univ) := by
  set M : ℝ := (Fintype.card (κ → ℤˣ) : ℝ) with hM
  have hM0 : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  let r : ℝ := (√M)⁻¹
  have hr : r ^ 2 * M = 1 := by
    simp only [r]
    rw [inv_pow, Real.sq_sqrt hM0.le, inv_mul_cancel₀ hM0.ne']
  have hr0 : 0 ≤ r := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let Q : τ → τ → (κ → ℤˣ) → (κ → ℤˣ) → ℂ := fun a b s s' =>
    ∑ k, ∑ l, (sign s k : ℂ) * sign s' l * D a b k l
  let x (β : τ → κ → ℂ) : τ → (κ → ℤˣ) → ℂ := fun a s => ∑ k, (sign s k : ℂ) * β a k
  let Q₁ : τ → τ → (κ → ℤˣ) → (κ → ℤˣ) → ℂ := fun a b s s' => (r : ℂ) ^ 2 * Q a b s s'
  let x₁ (β : τ → κ → ℂ) : τ → (κ → ℤˣ) → ℂ := fun a s => r * x β a s
  let e₁ : (κ → ℤˣ) → ℂ := fun s => ((r * dot e (sign s) : ℝ) : ℂ)
  have hQ : ∀ a b s s', Q a b s s' = Q b a s' s := fun a b s s' => by
    simp only [Q]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by rw [hD a b]; ring
  have hv (β : τ → κ → ℂ) (T : Finset τ) (α) : tensor Q₁ (x₁ β) T α = (r : ℂ) ^ T.card * value β D T α :=
    tensor_scale hQ r _ T rfl α
  have hcard : (Fintype.card (τ → κ → ℤˣ) : ℝ) = M ^ Fintype.card τ := by
    rw [Fintype.card_fun]
    push_cast
    rfl
  have hs (β : τ → κ → ℂ) (T : Finset τ) : size T (tensor Q₁ (x₁ β) T) = energy β D T := by
    simp only [size, hv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
      mul_pow, ← mul_sum]
    rw [energy, avg, hcard, ← hM]
    have h1 : (r ^ T.card) ^ 2 * M ^ T.card = 1 := by
      rw [← pow_mul, mul_comm T.card, pow_mul, ← mul_pow, hr, one_pow]
    rw [mul_right_comm, h1, one_mul]
  have hw (β : τ → κ → ℂ) : overlap (tensor Q₁ (x₁ β) univ) (shift Q₁ (x₁ β) u e₁ univ) =
      work β D u e := by
    have h1 (α) : conj (tensor Q₁ (x₁ β) univ α) * shift Q₁ (x₁ β) u e₁ univ α =
        (((r ^ 2) ^ Fintype.card τ : ℝ) : ℂ) * (conj (value β D univ α) * change β D u e α) := by
      rw [shift, change, hv, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have h2 : (univ.erase k : Finset τ).card + 1 = Fintype.card τ := by
        rw [card_erase_add_one (mem_univ k), card_univ]
      rw [hv, card_univ, ← h2]
      simp only [e₁, map_mul, map_pow, Complex.conj_ofReal]
      push_cast
      ring
    have h3 : (r ^ 2) ^ Fintype.card τ = (M ^ Fintype.card τ)⁻¹ := by
      rw [eq_inv_of_mul_eq_one_left hr, inv_pow]
    rw [overlap, sum_congr rfl fun α _ => h1 α, ← mul_sum, Complex.re_ofReal_mul, work, avg, hcard, h3,
      Complex.re_sum, div_eq_inv_mul]
  have key := pointwise (Q := Q₁) (x := x₁ β) (y := x₁ β') (C := q) (u := u) (e := e₁) (δ := t)
    (fun a b s s' => by simp only [Q₁, hQ a b]) hq0 (fun a b hab => by
      refine le_trans (le_of_eq ?_) (hq a b hab)
      simp only [Q₁, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, mul_pow,
        ← mul_sum, avg, sum_div]
      rw [← hM, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [← sum_div, ← sum_div, div_div, eq_div_iff (by positivity)]
      change (r ^ 2) ^ 2 * (∑ s', ‖Q a b s s'‖ ^ 2) * (M * M) = ∑ s', ‖Q a b s s'‖ ^ 2
      linear_combination (r ^ 2 * M + 1) * (∑ s', ‖Q a b s s'‖ ^ 2) * hr) hu (by
        have h1 := avg_dot_sq e
        rw [he, avg, div_eq_one_iff_eq (by rw [← hM]; exact hM0.ne'), ← hM] at h1
        simp only [e₁, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← mul_sum]
        rw [h1, hr]) (fun a s => by
      have h1 : x β' a s - x β a s = ((-t * u a * dot e (sign s) : ℝ) : ℂ) := by
        simp only [x, dot, ← sum_sub_distrib, ← mul_sub]
        rw [mul_sum]
        push_cast
        refine sum_congr rfl fun k _ => ?_
        have := hb a k
        push_cast at this
        linear_combination -(sign s k : ℂ) * this
      simp only [x₁, e₁, ← mul_sub, h1]
      push_cast
      ring)
  rw [hs, hs, hw, hw, abs_of_nonneg ht] at key
  have hl : level Q₁ (x₁ β) (x₁ β') = fun T => √(energy β D T * energy β' D T) := by
    funext T
    rw [level, hs, hs]
  rw [hl] at key
  exact key

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity
end
