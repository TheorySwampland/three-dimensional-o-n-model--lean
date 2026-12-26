module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Amplitude

/-! Accounting for the differences which have not yet been joined when a branch
ends in an error. The number of moments used by the merging is enlarged by a
fixed factor to pay for these slots, slow/fine.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset Cumulant Cumulant.Model

variable {ι : Type} {P : Param} {τ : ι → ℕ} {a g : ι → ℝ} {c : ℝ}

/-- Slotwise estimates. A joined label costs at most `c` times its desired
gain, an earlier error can pay the reciprocal gain by the scale ratio. -/
structure Price (P : Param) (τ : ι → ℕ) (a g : ι → ℝ) (c : ℝ) : Prop where
  one : 1 ≤ c
  time : ∀ i, τ i ≤ P.J
  nonneg : ∀ i, 0 ≤ a i
  gain : ∀ i, 0 ≤ g i
  idle : ∀ i, τ i = 0 → 1 ≤ g i
  joined : ∀ i, 0 < τ i → a i ≤ c * g i
  earlier : ∀ i t, t < τ i → 1 ≤ g i * (P.L / P.M ^ t) ^ (25:ℕ)

/-- At the last layer all labels have already gained. -/
def loss (P : Param) (t : ℕ) : ℕ := if t < P.J then 25 else 0

theorem ratio_ge (hP : P.Fits) (hJ : (P.M:ℝ) ^ P.J ≤ P.L) {t : ℕ} (ht : t ≤ P.J) :
    1 ≤ P.L / P.M ^ t := by
  have hM := hP.M_pos
  rw [one_le_div (by positivity)]
  exact (pow_le_pow_right₀ (by exact_mod_cast (by have := hP.three; omega : 1 ≤ P.M)) ht).trans hJ

variable [Fintype ι] [DecidableEq ι]

theorem Price.budget_le (h : Price P τ a g c) (hP : P.Fits) (hJ : (P.M:ℝ)^P.J ≤ P.L)
    {t : ℕ} (ht : t ≤ P.J) :
    2 ^ #(pending τ t) * budget τ a (P.Λ ^ Fintype.card ι) t ≤
      (2*c) ^ Fintype.card ι * (∏ i, g i) * P.Λ ^ Fintype.card ι *
        ((P.L / P.M ^ t) ^ loss P t) ^ Fintype.card ι := by
  have hΛ := hP.one
  have hc := h.one
  have hX := one_le_pow₀ (ratio_ge hP hJ ht) (n := loss P t)
  have hs : ∏ i ∈ pending τ 0 \ pending τ t, a i ≤
      ∏ i, c * g i * (P.L / P.M ^ t) ^ loss P t := by
    rw [← Fintype.prod_ite_mem]
    refine prod_le_prod₀ (fun i _ => by split; exact h.nonneg i; exact zero_le_one) fun i _ => ?_
    have hg := h.gain i
    split
    next hi =>
      exact (h.joined i (mem_pending.mp (mem_sdiff.mp hi).1)).trans
        (le_mul_of_one_le_right (by positivity) hX)
    next hi =>
      have h₀ : τ i = 0 ∨ t < τ i := by
        simp only [mem_sdiff,mem_pending] at hi
        omega
      rcases h₀ with h₀ | h₀
      · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc (h.idle i h₀)) hX
      · rw [loss, ite_eq_left (h₀.trans_le (h.time i)), mul_assoc]
        exact one_le_mul_of_one_le_of_one_le hc (h.earlier i t h₀)
  have h₂ : (2:ℝ) ^ #(pending τ t) ≤ 2 ^ Fintype.card ι :=
    pow_le_pow_right₀ (by norm_num) (card_le_univ _)
  rw [budget, ← mul_assoc]
  have h₃ : 0 ≤ ∏ i ∈ pending τ 0 \ pending τ t, a i := prod_nonneg fun i _ => h.nonneg i
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h₂ hs h₃ (by positivity))
    (pow_nonneg (zero_le_one.trans hΛ) _)).trans_eq ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, mul_pow]
  ring

theorem combine_ratio (hP : P.Fits) (hρ : 1 ≤ P.ρ) (hJ : (P.M:ℝ)^P.J ≤ P.L)
    {m t : ℕ} (hm : 26*m ≤ P.d) (ht : t ≤ P.J) :
    ((P.L / P.M ^ t) ^ loss P t) ^ m * (P.L / P.M ^ t) ^ (P.ρ * m) ≤
      (P.L / P.M ^ t) ^ (P.ρ * ((if t < P.J then P.d else m : ℕ):ℝ)) := by
  have hx := ratio_ge hP hJ ht
  unfold loss
  split
  next h =>
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add (one_pos.trans_le hx)]
    refine Real.rpow_le_rpow_of_exponent_le hx ?_
    have hm' : (26:ℝ) * m ≤ P.d := by exact_mod_cast hm
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hm' hP.ρ]
  next h => simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
