module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Trade

/-! Uniform position estimates for multiple centers. Enlarging the integer
parameter absorbs the constants in the rank integral before choosing the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset Cumulant.Count

variable {n : ℕ} {K L : ℝ}

/-- A single choice of `n` works for all box sizes and center displacements. -/
structure Budget (K : ℝ) (n : ℕ) : Prop where
  base : 72 ≤ (n:ℝ)
  one : 1 ≤ K
  max : K ≤ n
  price : ∀ L : ℝ, 1 ≤ L → ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ n →
    ∀ (o : ι → Site) (X : Finset (ι → Site)),
    (∀ x ∈ X, ∀ i c, |(x i c:ℝ) - o i c| ≤ K * L) →
    ∑ x ∈ X, Real.exp ((1-1/20000) * fullEnergy L x) ≤
      (n:ℝ)^(208*Fintype.card ι) * L^(3*Fintype.card ι)

theorem exists_budget (hk : 1 ≤ K) : ∃ n₀ : ℕ, ∀ n ≥ n₀, Budget K n := by
  obtain ⟨C,hc,h⟩ := Mirror.Price.full_sum (α := 1-1/20000) (by norm_num) (by norm_num) hk
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge (max 72 (max K C))
  refine ⟨n₀,fun n hn => ?_⟩
  have h' := hn₀.trans (Nat.cast_le.mpr hn)
  obtain ⟨hb,hk',hc'⟩ := (max_le_iff.mp h').imp_right max_le_iff.mp
  have hn₁ : 1 ≤ (n:ℝ) := hc.trans hc'
  refine ⟨hb,hk,hk',fun L hL ι _ hr o X hx => ?_⟩
  refine (h n (by exact_mod_cast hn₁) L hL ι hr o X hx).trans (mul_le_mul_of_nonneg_right ?_
    (by positivity))
  calc _ ≤ ((n:ℝ)^2)^(6*Fintype.card ι) := by rw [sq]; gcongr
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ hn₁ (by omega)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Finset (ι → Site)}
  {o z : ι → Site} {d : ι → ℕ} {D : Finset ι}

theorem Budget.restrict (h : Budget K n) (hr : 1 ≤ Fintype.card ι) (hr' : Fintype.card ι ≤ n)
    (hL : 1 ≤ L) (hd : ∀ i ∈ D, 1 ≤ d i ∧ 1 ≤ L/d i)
    (hx : ∀ x ∈ X, ∀ i c, |(x i c:ℝ) - o i c| ≤ K*L)
    (hf : ∀ x ∈ X, ∀ i ∈ D, ¬Clear x z (margin ((n:ℝ)^20) L (d i)) i)
    (v : ι → Site) : ∑ x ∈ X, fullPrice L (x+v) ^ 2 ≤
      (n:ℝ)^(209*Fintype.card ι) * L^(3*Fintype.card ι) * rate D L d (1/16000000) := by
  have hX := failure_count h.base hr' h.one h.max hL hd hx hf
  have hs := h.price L hL ι hr' (o+v) (X.image (· + v)) fun y hy i c => by
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hy
    simpa using hx x hx' i c
  rw [sum_image (add_left_injective v).injOn] at hs
  simp only [fullPrice_sq]
  refine (price_trade (E := fun x => fullEnergy L (x+v)) (zero_lt_one.trans_le hL) hd hX hs).trans ?_
  have hn₁ : 1 ≤ (n:ℝ) := by linarith [h.base]
  rw [← add_mul,← two_mul,show 209 * Fintype.card ι = Fintype.card ι + 208 * Fintype.card ι by ring,
    pow_add]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ?_ (by positivity)) (by positivity)) (rate_nonneg (by linarith))
  exact (show (2:ℝ) ≤ n by linarith [h.base]).trans (le_self_pow₀ hn₁ (by omega))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
