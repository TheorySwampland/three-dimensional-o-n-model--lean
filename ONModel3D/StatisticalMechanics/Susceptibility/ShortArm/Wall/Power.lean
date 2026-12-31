module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wall.Result
import Mathlib.Tactic

/-! A polynomial wall preserves arbitrary inverse powers of the scale.
The required input power is chosen before the finite graph, the
couplings, the wall and the sites. The same choice covers both signs
of the field and all coordinates of the observed spin. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wall

open Filter
open LeeYang (mean bias)

private theorem factor {I : Type*} {S : Finset I} {u : I → ℝ} {n b : ℝ}
    {Q P : ℕ} (hn : 8 ≤ n) (hS : (S.card:ℝ) ≤ n^30) (hb : |b| ≤ n^Q)
    (hu : ∀ i ∈ S, u i ≤ 1 / n^((Q+30+(P+1)*2+1)*2)) :
    4 * (|b|+1) * Real.sqrt (S.card * ∑ i ∈ S, u i) ≤ (1 / n^(P+1))^2 := by
  let E := Q+30+(P+1)*2+1
  have hp : 0 < n := by linarith
  have hl : |b|+1 ≤ 2*n^Q := by
    rw [two_mul]
    exact add_le_add hb (one_le_pow₀ (by linarith))
  have he : (∑ i ∈ S, u i) ≤ S.card * (1 / n^(E*2)) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hu
  have hh : Real.sqrt (S.card * ∑ i ∈ S, u i) ≤ S.card / n^E := by
    rw [Real.sqrt_le_iff,div_pow,← pow_mul]
    refine ⟨by positivity,(mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq ?_⟩
    ring
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 4))
    (hh.trans (div_le_div_of_nonneg_right hS (by positivity)))
    (Real.sqrt_nonneg _) (by positivity)).trans ?_
  rw [show n^E = n^Q*n^30*(n^(P+1))^2*n by unfold E; rw [pow_succ,pow_add,pow_add,pow_mul]]
  field_simp
  linarith only [hn]

private theorem step (P : ℕ) {n : ℝ} (hn : 8 ≤ n) :
    let t := 1 / n^(P+1)
    0 < t ∧ t ≤ 1/4 ∧ 2*t ≤ 1/n^P := by
  have hp : 0 < n := by linarith
  have h₁ := one_le_pow₀ (show 1 ≤ n by linarith) (n := P)
  rw [pow_succ]
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num)
    ((by linarith : (4:ℝ) ≤ n).trans (le_mul_of_one_le_left hp.le h₁)),?_⟩
  field_simp
  linarith only [hn]

theorem power (Q P : ℕ) :
    ∃ M : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ {I : Type*} [Fintype I] {N : ℕ+} {a j : Fin N} {H : (I → Spin N) → ℝ}
        {x : I} {S : Finset I} {b : ℝ},
      Signal.Bound a H → Continuous H → a ≠ j → S.card ≤ n^30 → |b| ≤ (n:ℝ)^Q →
      mean H (bias x a) = 0 →
      (∀ i ∈ S, mean H (fun σ => bias x a σ * bias i a σ) ≤ 1 / (n:ℝ)^M) →
      (∀ y ∈ S, |mean (add H j S b) (fun σ => bias x a σ * bias y a σ)| ≤ 1 / (n:ℝ)^P) ∧
      (∀ k : Fin N, |mean (add H j S b) (bias x k) - mean H (bias x k)| ≤ 1 / (n:ℝ)^P) := by
  refine ⟨(Q+30+(P+1)*2+1)*2,?_⟩
  filter_upwards [eventually_ge_atTop 8] with n hn I inst N a j H x S b hs hH haj hS hb hx hu
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨ht,ht',hp⟩ := step P hn'
  have hf := factor (P := P) hn' (by exact_mod_cast hS : (S.card:ℝ) ≤ (n:ℝ)^30) hb hu
  constructor
  · intro y hy
    refine (pair hs hH haj hy b hx ht ht').trans (le_trans ?_ hp)
    rw [two_mul]
    exact add_le_add ((div_le_iff₀ ht).mpr (by rwa [← sq])) le_rfl
  intro k
  refine (change hs haj S b x k).trans (hf.trans (le_trans ?_ hp))
  rw [sq,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (ht'.trans (by norm_num)) ht.le

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wall
