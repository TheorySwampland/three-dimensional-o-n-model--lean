module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.BlockGreen

/-! Three-dimensional shell estimate for the regularized Green function in
`centerstep/band.md`. Summing the square over a shell of radius `n` costs at most
`108 / (a+n)^2`. A telescoping primitive keeps the estimate uniform in the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band

open StatMech.FrontierA StatMech.Lattice

variable {a : ℝ}

private theorem shell_card (n : ℕ) (hn : 1 ≤ n) :
    ((boxSV_vbF 3 n).card : ℝ) ≤ 54 * (n : ℝ) ^ 2 := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ 2 * (3 : ℕ) * (2 * (n : ℝ) + 1) ^ (3 - 1 : ℕ) := integerMomentumShell_card_le _ _ hn
    _ ≤ 2 * (3 : ℕ) * (3 * (n : ℝ)) ^ (3 - 1 : ℕ) := by
      gcongr
      linarith
    _ = _ := by norm_num; ring

private theorem shell_bound (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ boxSV_vbF 3 n, 1 / (a ^ 2 + integerMomentumNormSq m) ^ 2 ≤
      108 / (a + n) ^ 2 := by
  have h₁ : (n : ℝ) ^ 2 ≤ a ^ 2 + (n : ℝ) ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
  have h₂ : (a + n) ^ 2 ≤ 2 * (a ^ 2 + (n : ℝ) ^ 2) := by nlinarith [sq_nonneg (a-n)]
  calc
    _ ≤ ∑ _m ∈ boxSV_vbF 3 n, 1 / (a ^ 2 + (n : ℝ) ^ 2) ^ 2 := by
      refine Finset.sum_le_sum fun m hm => ?_
      gcongr
      exact natCast_sq_le_integerMomentumNormSq_of_mem_shell hn hm
    _ ≤ 54 * (n : ℝ) ^ 2 * (1 / (a ^ 2 + (n : ℝ) ^ 2) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (shell_card n hn) (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ 54 * (a ^ 2 + (n : ℝ) ^ 2) * (2 * (a ^ 2 + (n : ℝ) ^ 2)) := by gcongr
        _ = _ := by ring

private theorem step (ha : 0 < a) (n : ℕ) :
    108 / (a + ((n+1 : ℕ) : ℝ)) ^ 2 ≤ 108 / (a + n) - 108 / (a + ((n+1 : ℕ) : ℝ)) := by
  push_cast
  rw [← add_assoc]
  generalize hx : a + (n : ℝ) = x
  have hx' : 0 < x := hx ▸ by positivity
  field_simp
  linarith

private theorem box_bound (ha : 0 < a) (M : ℕ) :
    ∑ m ∈ integerMomentumBoxWithoutZero 3 M, 1 / (a ^ 2 + integerMomentumNormSq m) ^ 2 ≤
      108 / a - 108 / (a + M) := by
  induction M with
  | zero =>
    have h : integerMomentumBoxWithoutZero 3 0 = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro m hm
      obtain ⟨hm, hne⟩ := Finset.mem_sdiff.mp hm
      apply hne
      refine Finset.mem_singleton.mpr (funext fun i => ?_)
      have hi := Finset.mem_Icc.mp ((boxSV_mem_boxF.mp hm) i)
      change m i = 0
      omega
    simp [h]
  | succ M ih =>
    rw [integerMomentumBoxWithoutZero_succ,
      Finset.sum_union (disjoint_integerMomentumBoxWithoutZero_shell_succ _ _)]
    exact (add_le_add ih ((shell_bound ha (M+1) (by omega)).trans (step ha M))).trans_eq
      (by ring)

theorem sum_shell_le (ha : 0 < a) (M : ℕ) :
    ∑ m ∈ integerMomentumBoxWithoutZero 3 M, 1 / (a ^ 2 + integerMomentumNormSq m) ^ 2 ≤
      108 / a :=
  (box_bound ha M).trans (sub_le_self _ (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band
end
