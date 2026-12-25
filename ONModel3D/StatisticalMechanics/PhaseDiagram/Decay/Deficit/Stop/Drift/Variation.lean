module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Remainder
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! A variation with a predictable majorant is a term of the divided drift. This allows the
exact extra-signal step and the mixed remainder to use their actual square budgets. The clock is
the square of the cumulative majorant, so the same deterministic threshold as for the other
terms applies, even for a report carrying a large extra signal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut

open Finset Matrix Schatten

variable {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {x : ℕ → Ω → ℝ}

/-- The increment of the square of the cumulative variation bound. -/
def variationClock (x : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range (j+1), x i ω)^2 - (∑ i ∈ range j, x i ω)^2

theorem variationClock_known (hx : ∀ j < K, T.Known j (x j)) (j : ℕ) (hj : j < K) :
    T.Known j (variationClock x j) := by
  intro ω ω' hs
  have h1 (k : ℕ) (hk : k ≤ j+1) : ∑ i ∈ range k, x i ω = ∑ i ∈ range k, x i ω' := by
    refine sum_congr rfl fun i hi => ?_
    have h2 := mem_range.mp hi
    exact hx i (by omega) ω ω' (T.anti (by omega) hs)
  rw [variationClock, variationClock, h1 j (by omega), h1 (j+1) le_rfl]

omit [Fintype Ω] in
theorem variationClock_nonneg (h0 : ∀ j ω, 0 ≤ x j ω) (j : ℕ) (ω : Ω) :
    0 ≤ variationClock x j ω := by
  rw [variationClock, sum_range_succ]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (sum_nonneg fun i _ => h0 i ω)
    (le_add_of_nonneg_right (h0 j ω)) 2)

omit [Fintype Ω] in
theorem variation_part {q M : ℕ} (hM : 0 < M) {d : ℝ} (hd : 0 < d)
    (h0 : ∀ j ω, 0 ≤ x j ω) {ω : Ω} (hs : ∑ j ∈ range K, x j ω ≤ d) (f : ℕ → Fin q)
    (hf : ∀ i e, f i = f e → Row.tick (variationClock x) M (d^2) i ω =
      Row.tick (variationClock x) M (d^2) e ω) (b : Fin q) :
    ∑ j ∈ part K f b, x j ω ≤ d * (M:ℝ)^(-(1/2):ℝ) := by
  rcases part_interval (K := K) (f := f) b with h | ⟨i,e,hie,he,hi,h⟩
  · rw [h, sum_empty]; positivity
  have h1 : ∑ j ∈ range K, variationClock x j ω ≤ d^2 := by
    rw [range_eq_Ico, show (∑ j ∈ Ico 0 K, variationClock x j ω) = (∑ j ∈ range K, x j ω)^2 -
      (∑ j ∈ range 0, x j ω)^2 from sum_Ico_sub (fun k => (∑ i ∈ range k, x i ω)^2) K.zero_le]
    exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (sum_nonneg fun j _ => h0 j ω) hs 2)
  have h2 := Row.tick_le (variationClock_nonneg h0) hM (sq_pos_of_pos hd) h1 hie he (hf i e hi)
  have h3 : ∑ j ∈ Ico i e, variationClock x j ω =
      (∑ j ∈ range e, x j ω)^2 - (∑ j ∈ range i, x j ω)^2 :=
    sum_Ico_sub (fun k => (∑ j ∈ range k, x j ω)^2) hie
  rw [h3] at h2
  refine (sum_le_sum_of_subset_of_nonneg h (fun j _ _ => h0 j ω)).trans ?_
  rw [sum_Ico_eq_sub _ hie]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), show (-(1/2:ℝ))*((2:ℕ):ℝ) = -1 by norm_num,
    Real.rpow_neg_one, ← div_eq_mul_inv]
  have h4 := sum_nonneg (s := range i) (fun j _ => h0 j ω)
  have h5 : ∑ j ∈ range i, x j ω ≤ ∑ j ∈ range e, x j ω :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hie) fun j _ _ => h0 j ω
  nlinarith [mul_le_mul_of_nonneg_left h5 h4]

omit [Fintype Ω] in
theorem variation_sum {q M : ℕ} (hM : 0 < M) {d γ : ℝ} (hd : 0 < d) (hγ : γ ≤ 1/2)
    (h0 : ∀ j ω, 0 ≤ x j ω) {ω : Ω} (hs : ∑ j ∈ range K, x j ω ≤ d) (f : ℕ → Fin q)
    (hf : ∀ i e, f i = f e → Row.tick (variationClock x) M (d^2) i ω =
      Row.tick (variationClock x) M (d^2) e ω) :
    ∑ b, (∑ j ∈ part K f b, x j ω)^2 ≤ d^2 * (M:ℝ)^(-γ) := by
  have h1 : ∑ b, ∑ j ∈ part K f b, x j ω ≤ d := by
    refine le_trans ?_ hs
    rw [← sum_biUnion]
    · refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => h0 j ω
      intro j hj
      obtain ⟨b,_,hb⟩ := mem_biUnion.mp hj
      exact mem_range.mpr (mem_part.mp hb).1
    · exact fun b _ b' _ hb => disjoint_left.mpr fun j hj hj' =>
        hb ((mem_part.mp hj).2.1.symm.trans (mem_part.mp hj').2.1)
  have h2 (b : Fin q) : (∑ j ∈ part K f b, x j ω)^2 ≤
      d * (M:ℝ)^(-γ) * ∑ j ∈ part K f b, x j ω := by
    rw [sq]
    refine mul_le_mul_of_nonneg_right ((variation_part hM hd h0 hs f hf b).trans ?_)
      (sum_nonneg fun j _ => h0 j ω)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) (by linarith)) hd.le
  refine (sum_le_sum fun b _ => h2 b).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)

/-- A term controlled by summing a predictable scalar bound. -/
def variationTerm {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    {G : ℕ → ℕ} (fixed : ∀ M, ℕ → Fin (G M)) {θ c₀ γ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hc : 1 ≤ c₀) (hγ : γ ≤ 1/2) (D : ℕ → Ω → Matrix R C ℝ)
    (h0 : ∀ j ω, 0 ≤ x j ω) (hx : ∀ j < K, T.Known j (x j))
    (hD : ∀ j < K, ∀ ω, norm 4 (D j ω) ≤ x j ω) : Term T K R C fixed θ c₀ γ where
  drift := D
  clock := variationClock x
  size := fun ω J => ∑ j ∈ J, x j ω
  full := fun ω => ∑ j ∈ range K, x j ω
  known := variationClock_known hx
  clock_nonneg := variationClock_nonneg h0
  size_nonneg := fun ω _ => sum_nonneg fun j _ => h0 j ω
  full_nonneg := fun ω => sum_nonneg fun j _ => h0 j ω
  splits := fun ω J hJ => by
    obtain ⟨q,S,hS,time,U,V,h₁,h₂,h₃⟩ := splits_steps (K := K) (fun j => D j ω) hJ
    refine ⟨q,S,hS,time,U,V,h₁,h₂,h₃.trans ((sum_le_sum fun j hj => hD j (hJ j hj) ω).trans ?_)⟩
    have h1 : ∑ j ∈ J, x j ω ≤ ∑ j ∈ range K, x j ω := sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_range.mpr (hJ j hj)) (fun j _ _ => h0 j ω)
    have h2 := sum_nonneg (s := J) (fun j _ => h0 j ω)
    have h3 := Real.rpow_le_rpow h2 h1 hθ
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg h2 (1-θ))
    rw [← Real.rpow_add_of_nonneg h2 (by linarith) hθ, sub_add_cancel, Real.rpow_one] at h4
    exact h4.trans (le_mul_of_one_le_left (h2.trans h4) hc)
  small := fun {M} hM {d} hd _ hω {_} f hf =>
    variation_sum hM hd hγ h0 hω f fun i e he => (hf i e he).1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
end
