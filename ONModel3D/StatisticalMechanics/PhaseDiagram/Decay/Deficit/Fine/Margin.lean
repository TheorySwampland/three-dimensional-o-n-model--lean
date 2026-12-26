module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Scale

/-! The projection margin and the price at an earlier error for a retained
difference, slow/fine.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Cumulant

variable {M L ε : ℝ} {J l d t : ℕ}

theorem Layer.before (h : Layer M L d J l) (hM : 1 < M) (hL : 1 ≤ L) (ht : t ≤ l) :
    (L/d) ^ (1/100 : ℝ) ≤ L / M^t :=
  h.small.trans (div_le_div_of_nonneg_left (by linarith) (pow_pos (by linarith) _)
    (pow_le_pow_right₀ hM.le ht))

theorem Layer.earlier (h : Layer M L d J l) (hM : 1 < M) (hL : 1 ≤ L) (hd : 1 ≤ d) (ht : t ≤ l) :
    1 ≤ (L/d)^(-(1/4):ℝ) * (L / M^t) ^ (25:ℕ) := by
  have hx : 0 < L/d := by positivity
  have he := pow_le_pow_left₀ (by positivity) (h.before hM hL ht) 25
  rw [← Real.rpow_mul_natCast hx.le, show (1/100:ℝ) * (25:ℕ) = 1/4 by norm_num] at he
  rw [Real.rpow_neg hx.le, one_le_inv_mul₀ (by positivity)]
  exact he

theorem Layer.gap_le (h : Layer M L d J l) (hM : 1 < M) (hL : 1 ≤ L)
    (hx : 1 ≤ L/d) (ht : t ≤ l) (hε : ε ≤ 1/2) : Count.gap M L ε t ≤ margin M L d := by
  have hm : 0 < M := by linarith
  have hl : 0 < L := by linarith
  have h1 : 1 ≤ L / M^t :=
    (Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/100)).trans (h.before hM hL ht)
  have h2 : (L / M^t) ^ (ε-1) ≤ (L/d)^(-(1/200) : ℝ) := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith : ε-1 ≤ -(1/2))) ?_
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) (h.before hM hL ht)
      (by norm_num : (-(1/2):ℝ) ≤ 0)).trans_eq ?_
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  rw [Count.gap, max_eq_right h1, margin]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ M^10 * L))
  rw [Real.rpow_sub (by positivity), Real.rpow_one]
  field_simp

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x z : ι → Site} {T : Finset ι} {b : ι → ℕ}

/-- The slots outside `T` have already been expanded. -/
def saving (T : Finset ι) (L : ℝ) (b : ι → ℕ) (k : ι) : ℝ :=
  if k ∈ T then (L / b k) ^ (-(1/4) : ℝ) else 1

theorem prod_saving (T : Finset ι) (L : ℝ) (b : ι → ℕ) :
    ∏ k, saving T L b k = ∏ k ∈ T, (L / b k) ^ (-(1/4) : ℝ) := Fintype.prod_ite_mem _ _

/-- There is a simultaneous choice of all release layers. -/
theorem plan_from {M : ℕ} (hM : 1 < (M:ℝ)) (hL : 1 ≤ L)
    {m r : ℕ} (hm : 0 < m) (hr : m < r) (hp : 100*m ≤ 49*r)
    (hJ : L ≤ (M:ℝ)^m * (M:ℝ)^J) (hε : ε ≤ 1/2)
    (hd : ∀ k ∈ T, 1 ≤ b k ∧ (M:ℝ)^r ≤ L / b k)
    (hv : ∀ k ∈ T, ∀ u, Even (z k u) ∧ |z k u| ≤ (b k:ℤ))
    (hc : ∀ k ∈ T, Clear x z (margin M L (b k)) k) :
    ∃ τ : ι → ℕ, pending τ 0 = T ∧ Plan x z τ b (saving T L b) M L ε J := by
  have hh (k : ι) : ∃ l : ℕ, (k ∈ T → Layer M L (b k) J l) ∧ (k ∉ T → l = 0) := by
    by_cases hk : k ∈ T
    · obtain ⟨l,hl⟩ := layer_from hM hL hm hr hp hJ (hd k hk).1 (hd k hk).2
      exact ⟨l,fun _ => hl,fun h => absurd hk h⟩
    · exact ⟨0,fun h => absurd h hk,fun _ => rfl⟩
  choose τ hτ h₀ using hh
  have ht (k : ι) (h : 0 < τ k) : k ∈ T := by_contra fun hk => h.ne' (h₀ k hk)
  have h1 (k : ι) (hk : k ∈ T) : 1 ≤ L / b k := (one_le_pow₀ hM.le).trans (hd k hk).2
  refine ⟨τ,?_,fun k => ?_,fun k => ?_,fun k hk => ?_,fun k hk => ?_,fun k hk => ?_,
    fun k t ht' => ?_,fun t k hk => ?_⟩
  · ext k
    exact mem_pending.trans ⟨ht k,fun hk => (hτ k hk).pos⟩
  · by_cases hk : k ∈ T
    · exact (hτ k hk).top
    · rw [h₀ k hk]; exact Nat.zero_le _
  · unfold saving
    split <;> positivity
  · have hn : k ∉ T := fun h => Nat.ne_of_gt (hτ k h).pos hk
    rw [saving, ite_eq_right hn]
  · have h := ht k hk
    refine ⟨(hd k h).1, ?_, hv _ h⟩
    exact_mod_cast ((hτ k h).side hM hL (hd k h).1 (h1 k h)).1
  · have h := ht k hk
    rw [saving, ite_eq_left h, Nat.cast_pow]
    exact ((hτ k h).side hM hL (hd k h).1 (h1 k h)).2
  · have h := ht k ht'.pos
    rw [saving, ite_eq_left h]
    exact (hτ k h).earlier hM hL (hd k h).1 ht'.le
  · have h := ht k (mem_pending.mp hk).pos
    exact (hc k h).mono ((hτ k h).gap_le hM hL (h1 k h) (mem_pending.mp hk) hε)

theorem exists_plan {M : ℕ} (hM : 1 < (M:ℝ)) (hL : 1 ≤ L)
    (hJ : L ≤ (M:ℝ)^13 * (M:ℝ)^J) (hε : ε ≤ 1/2)
    (hd : ∀ k ∈ T, 1 ≤ b k ∧ (M:ℝ)^40 ≤ L / b k)
    (hv : ∀ k ∈ T, ∀ u, Even (z k u) ∧ |z k u| ≤ (b k:ℤ))
    (hc : ∀ k ∈ T, Clear x z (margin M L (b k)) k) :
    ∃ τ : ι → ℕ, pending τ 0 = T ∧ Plan x z τ b (saving T L b) M L ε J :=
  plan_from (m := 13) (r := 40) hM hL (by decide) (by decide) (by decide) hJ hε hd hv hc

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
