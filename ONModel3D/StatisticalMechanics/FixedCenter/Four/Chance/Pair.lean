module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance.Endpoint

/-! Separate diagonal and off-diagonal endpoint costs before changing
the sampling configuration, anisotropy/modulus.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance

open Finset Moderate
variable {T : Type} [Fintype T] [DecidableEq T] {p h t D L : ℝ}

theorem sum_other (p : ℝ) (c : Bool) (Q : (T → Bool) → T → T → ℝ) :
    (∑ ω, coin p ω * ∑ i ∈ univ.filter (fun i => ω i = c),
      ∑ j ∈ (univ.filter (fun j => ω j = c)).erase i, Q ω i j) =
      ∑ i, ∑ j ∈ univ.erase i, ∑ ω,
        coin p ω * (if ω i = c ∧ ω j = c then Q ω i j else 0) := by
  rw [sum_rows p c (fun ω i => ∑ j ∈ (univ.filter (fun j => ω j = c)).erase i, Q ω i j)]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hi : ω i = c <;> simp [hi, ← filter_erase, sum_filter, mul_sub, mul_sum]

theorem diagonal_le (hp : 0 < p) (hp₁ : p ≤ 1/2) (F : (T → Bool) → T → ℝ)
    (hF : ∀ ω i, 0 ≤ F ω i) :
    (∑ ω, coin p ω * ∑ i ∈ selected ω, F ω i) ≤
      4*p * (∑ ω, coin p ω * ∑ i ∈ vacant ω, F (force ω i) i) := by
  unfold selected vacant
  rw [sum_rows p true F, sum_rows p false (fun ω i => F (force ω i) i), mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine (single_le hp hp₁ i (fun ω => F ω i) (fun ω => hF ω i)).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith)
    (sum_nonneg fun ω _ => mul_nonneg (Variance.coin_nonneg hp.le (by linarith) ω)
      (ite_nonneg (hF _ _) le_rfl))

theorem pairs_le (hp : 0 < p) (hp₁ : p ≤ 1/2) (Q : (T → Bool) → T → T → ℝ)
    (hQ : ∀ ω i j, 0 ≤ Q ω i j) :
    (∑ ω, coin p ω * ∑ i ∈ selected ω, ∑ j ∈ selected ω, Q ω i j) ≤
      4*p * (∑ ω, coin p ω * ∑ i ∈ vacant ω, Q (force ω i) i i) +
      4*p^2 * (∑ ω, coin p ω * ∑ i ∈ vacant ω, ∑ j ∈ (vacant ω).erase i, Q (both ω i j) i j) := by
  have hd := diagonal_le hp hp₁ (fun ω i => Q ω i i) (fun ω i => hQ ω i i)
  have ho : (∑ ω, coin p ω * ∑ i ∈ selected ω, ∑ j ∈ (selected ω).erase i, Q ω i j) ≤
      4*p^2 * (∑ ω, coin p ω * ∑ i ∈ vacant ω, ∑ j ∈ (vacant ω).erase i, Q (both ω i j) i j) := by
    unfold selected vacant
    rw [sum_other p true Q, sum_other p false (fun ω i j => Q (both ω i j) i j), mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun j hj => double_le hp hp₁ i j (ne_of_mem_erase hj)
      (fun ω => Q ω i j) (fun ω => hQ ω i j)
  refine le_trans (le_of_eq ?_) (add_le_add hd ho)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rw [← mul_add, ← sum_add_distrib]
  exact congrArg (coin p ω * ·) (sum_congr rfl fun i hi =>
    (add_sum_erase (selected ω) (Q ω i) hi).symm)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance
end
