module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Diagonal

/-! The upper spectrum is controlled on symmetric neighbourhoods
by its diagonal. The other spectrum is charged its full squared mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Matrix Finset
open PhaseDiagram.Decay.Deficit.Schatten (eigenvector eigenvector_dot mulVec_eigenvector
  func func_congr func_mul func_mulVec func_transpose func_posSemidef func_add func_id
  func_one dot_func bessel_eigenvector posSemidef_transpose sum_eigenvector)

variable {T : Type} [Fintype T] [DecidableEq T] {K D : Matrix T T ℝ} {L e : ℝ}

omit [DecidableEq T] in
theorem gram_col (A B : Matrix T T ℝ) (i j : T) : (Aᵀ * B) i j = A.col i ⬝ᵥ B.col j := rfl

theorem entry_square (hK : K.PosSemidef) (i j : T) : K i j ^ 2 ≤ K i i * K j j := by
  have h := dot_sq_le ((root hK).col i) ((root hK).col j)
  rwa [← gram_col, root_gram, root_col, root_col] at h

theorem Scale.rank_le (h : Scale K D L e) (hK : K.PosSemidef) (hL : 0 < L) :
    ((indices hK (4 * L)).card : ℝ) ≤ size K D e / L := by
  apply (le_div_iff₀ hL).mpr
  linarith only [(indices_le hK (4 * L)).trans (h.trace_le hK)]

private theorem neighbours (B : T → Finset T) (hb : ∀ i j, j ∈ B i ↔ i ∈ B j)
    {C : ℝ} (hc : ∀ i, ((B i).card : ℝ) ≤ C) (d : T → ℝ) :
    ∑ i, ∑ j ∈ B i, (d i ^ 2 + d j ^ 2) ≤ 2 * C * ∑ i, d i ^ 2 := by
  have hre : (∑ i, ∑ j ∈ B i, d j ^ 2) = ∑ i, ∑ _j ∈ B i, d i ^ 2 := by
    have ht (i : T) : B i = univ.filter fun j => j ∈ B i := by simp
    calc
      _ = ∑ i, ∑ j, if j ∈ B i then d j ^ 2 else 0 := by
        simp only [← Finset.sum_filter, filter_mem_eq_inter, univ_inter]
      _ = ∑ j, ∑ i, if i ∈ B j then d j ^ 2 else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by simp only [hb i j]
      _ = _ := by simp only [← Finset.sum_filter, ← ht]
  simp only [sum_add_distrib]
  rw [hre, ← two_mul, mul_assoc]
  conv_rhs => rhs; rw [Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) zero_le_two
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)

theorem near (hK : K.PosSemidef) (S : ℝ) (B : T → Finset T)
    (hb : ∀ i j, j ∈ B i ↔ i ∈ B j) {C : ℝ} (hc : ∀ i, ((B i).card : ℝ) ≤ C) :
    ∑ i, ∑ j ∈ B i, (K i j)^2 ≤
      2 * mass (lower hK S) + 2 * C * ∑ i, upper hK S i i ^ 2 := by
  have he (i j : T) : K i j ^ 2 ≤
      2 * lower hK S i j ^ 2 + (upper hK S i i ^ 2 + upper hK S j j ^ 2) := by
    have h : K i j = lower hK S i j + upper hK S i j :=
      congrArg (fun A : Matrix T T ℝ => A i j) (lower_add_upper hK S).symm
    rw [h]
    nlinarith only [entry_square (upper_psd hK S) i j,
      sq_nonneg (lower hK S i j - upper hK S i j),
      sq_nonneg (upper hK S i i - upper hK S j j)]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => he i j).trans ?_
  simp only [sum_add_distrib]
  have h := neighbours B hb hc (fun i => upper hK S i i)
  simp only [sum_add_distrib] at h
  refine add_le_add ?_ h
  simp only [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _)) zero_le_two

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
