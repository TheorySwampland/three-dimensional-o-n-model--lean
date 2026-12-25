module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Moment

/-! Doob's maximal inequality on a finite probability tree, used for the square function
of positive/dominance.md. The proof sums the pathwise bound of `max ^ p` by its increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree

open Finset

variable {Ω : Type} [Fintype Ω] {T : Tree Ω} {E : Type} [AddCommGroup E] [Module ℝ E]
variable {X : ℕ → Ω → ℝ} {p : ℝ} {s t : ℕ}

theorem Martingale.cond_eq {M : ℕ → Ω → E} (h : T.Martingale M) (hs : T.Known s (M s))
    (hst : s ≤ t) : T.cond s (M t) = M s := by
  induction t, hst using Nat.le_induction with
  | base => exact cond_of_known hs
  | succ t hst ih => rw [← ih, h t, T.cond_cond hst]

theorem le_cond_of_le (hs : T.Known s (X s)) (h : ∀ s ω, X s ω ≤ T.cond s (X (s+1)) ω)
    (hst : s ≤ t) (ω : Ω) : X s ω ≤ T.cond s (X t) ω := by
  induction t, hst using Nat.le_induction with
  | base => rw [cond_of_known hs]
  | succ t hst ih =>
    refine ih.trans ?_
    rw [← T.cond_cond hst (X (t+1))]
    exact cond_mono (h t) ω

/-- The running maximum. -/
def maximal (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => X 0
  | s+1 => fun ω => max (maximal X s ω) (X (s+1) ω)

omit [Fintype Ω] in
theorem le_maximal (X : ℕ → Ω → ℝ) (h : s ≤ t) (ω : Ω) : X s ω ≤ maximal X t ω := by
  induction t, h using Nat.le_induction with
  | base => cases s with
    | zero => exact le_rfl
    | succ s => exact le_max_right _ _
  | succ t _ ih => exact ih.trans (le_max_left _ _)

omit [Fintype Ω] in
theorem exists_maximal (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ∃ s ≤ t, maximal X t ω = X s ω := by
  induction t with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ t ih =>
    rcases max_choice (maximal X t ω) (X (t+1) ω) with h | h
    · obtain ⟨s,hs,h'⟩ := ih
      exact ⟨s,hs.trans t.le_succ,h.trans h'⟩
    · exact ⟨t+1,le_rfl,h⟩

theorem known_maximal (h : ∀ s, T.Known s (X s)) (s : ℕ) : T.Known s (maximal X s) := by
  induction s with
  | zero => exact h 0
  | succ s ih => exact (ih.mono s.le_succ).comp₂ (h (s+1)) max

/-- The pathwise bound of one increment, from Young's inequality. -/
private theorem rpow_sub_le (hp : 1 < p) {y z : ℝ} (hz : 0 ≤ z) (h : z ≤ y) :
    y ^ p - z ^ p ≤ p / (p-1) * (y * (y ^ (p-1) - z ^ (p-1))) := by
  have hc := Real.HolderConjugate.conjExponent hp
  have h1 := Real.young_inequality_of_nonneg (hz.trans h) (Real.rpow_nonneg hz (p-1)) hc
  have hp1 : 0 < p - 1 := by linarith
  have h2 : (z ^ (p-1)) ^ p.conjExponent = z ^ p := by
    rw [← Real.rpow_mul hz, Real.conjExponent, mul_div_cancel₀ _ hp1.ne']
  have h3 : y ^ p = y * y ^ (p-1) := by
    rw [← Real.rpow_one_add' (hz.trans h) (by linarith), add_sub_cancel]
  rw [h2, Real.conjExponent] at h1
  have h4 : p / (p-1) * (y * z ^ (p-1)) ≤ y ^ p / (p-1) + z ^ p := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    field_simp
  have h5 : p / (p-1) * y ^ p = y ^ p / (p-1) + y ^ p := by
    field_simp
    ring
  rw [mul_sub, mul_sub, ← h3]
  linarith

/-- Doob's maximal inequality for the mean of a power. -/
theorem mean_maximal_le (hp : 1 < p) (h0 : ∀ s ω, 0 ≤ X s ω) (hk : ∀ s, T.Known s (X s))
    (h : ∀ s ω, X s ω ≤ T.cond s (X (s+1)) ω) (hst : s ≤ t) :
    T.mean (fun ω => maximal X s ω ^ p) ≤
      p / (p-1) * T.mean fun ω => X t ω * maximal X s ω ^ (p-1) := by
  have hp1 : 0 < p - 1 := by linarith
  have hc : 0 ≤ p / (p-1) := by positivity
  have m0 (s : ℕ) (ω : Ω) : 0 ≤ maximal X s ω := (h0 0 ω).trans (le_maximal X s.zero_le ω)
  have key {s : ℕ} (hst : s ≤ t) {K : Ω → ℝ} (hK : ∀ ω, 0 ≤ K ω) (hKs : T.Known s K) :
      T.mean (fun ω => X s ω * K ω) ≤ T.mean fun ω => X t ω * K ω := by
    have h1 := T.mean_cond_mul s (X t) K
    rw [cond_of_known hKs] at h1
    rw [← h1]
    exact mean_mono fun ω => mul_le_mul_of_nonneg_right (le_cond_of_le (hk s) h hst ω) (hK ω)
  induction s with
  | zero =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (key hst
      (fun ω => Real.rpow_nonneg (m0 0 ω) (p-1)) ((hk 0).comp (· ^ (p-1)))) hc)
    rw [← T.mean_mul]
    refine mean_mono fun ω => ?_
    have h1 := rpow_sub_le hp le_rfl (h0 0 ω)
    rwa [Real.zero_rpow (by linarith), Real.zero_rpow hp1.ne', sub_zero, sub_zero] at h1
  | succ s ih =>
    have ih := ih (s.le_succ.trans hst)
    let K : Ω → ℝ := fun ω => maximal X (s+1) ω ^ (p-1) - maximal X s ω ^ (p-1)
    have hm (ω : Ω) : maximal X s ω ≤ maximal X (s+1) ω := le_max_left _ _
    have hK (ω : Ω) : 0 ≤ K ω := sub_nonneg.2 (Real.rpow_le_rpow (m0 s ω) (hm ω) hp1.le)
    have hKs : T.Known (s+1) K := (known_maximal hk (s+1)).comp₂
      ((known_maximal hk s).mono s.le_succ) fun a b => a ^ (p-1) - b ^ (p-1)
    have h1 : T.mean (fun ω => maximal X (s+1) ω ^ p - maximal X s ω ^ p) ≤
        T.mean fun ω => p / (p-1) * (X (s+1) ω * K ω) := by
      refine mean_mono fun ω => ?_
      rcases le_total (X (s+1) ω) (maximal X s ω) with h2 | h2
      · have h3 : maximal X (s+1) ω = maximal X s ω := max_eq_left h2
        simp only [K, h3, sub_self, mul_zero, le_refl]
      · have h3 : maximal X (s+1) ω = X (s+1) ω := max_eq_right h2
        simp only [K, h3]
        exact rpow_sub_le hp (m0 s ω) h2
    rw [T.mean_sub, T.mean_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (key hst hK hKs) hc
    simp only [K, mul_sub, T.mean_sub] at h1 h2
    linarith

/-- Doob's maximal inequality. -/
theorem moment_maximal_le (hp : 1 < p) (h0 : ∀ s ω, 0 ≤ X s ω) (hk : ∀ s, T.Known s (X s))
    (h : ∀ s ω, X s ω ≤ T.cond s (X (s+1)) ω) (t : ℕ) :
    T.moment p (maximal X t) ≤ p / (p-1) * T.moment p (X t) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hc := Real.HolderConjugate.conjExponent hp
  have m0 (ω : Ω) : 0 ≤ maximal X t ω := (h0 0 ω).trans (le_maximal X t.zero_le ω)
  have h1 := (mean_maximal_le (s := t) (t := t) hp h0 hk h le_rfl).trans
    (mul_le_mul_of_nonneg_left (T.mean_mul_le hc _ _) (by positivity))
  have h2 := T.moment_rpow hp0 (maximal X t)
  have h3 := T.moment_pow hc.symm.pos hp1 (maximal X t)
  rw [Real.conjExponent, mul_div_cancel₀ _ hp1.ne'] at h3
  simp only [abs_of_nonneg (m0 _)] at h2 h3
  rw [← h2, Real.conjExponent, h3] at h1
  rcases (T.moment_nonneg p (maximal X t)).eq_or_lt with h4 | h4
  · rw [← h4]
    exact mul_nonneg (by positivity) (T.moment_nonneg p (X t))
  · refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos h4 (p-1))
    rw [← Real.rpow_one_add' h4.le (by linarith), add_sub_cancel]
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree
end
