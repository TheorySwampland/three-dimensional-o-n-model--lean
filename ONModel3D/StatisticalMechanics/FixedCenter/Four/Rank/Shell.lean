module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Scale

/-! Summing the eigenvalue bounds in shells. The supplied levels
may have arbitrary spacings. For dyadic lengths the thresholds grow by four. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Matrix Finset
open PhaseDiagram.Decay.Deficit.Schatten (eigenvector eigenvector_dot mulVec_eigenvector
  func func_congr func_mul func_mulVec func_transpose func_posSemidef func_add func_id
  func_one dot_func bessel_eigenvector posSemidef_transpose sum_eigenvector)

variable {T : Type} [Fintype T] [DecidableEq T] {K D : Matrix T T ℝ} {L e : ℝ}

theorem lower_initial (hK : K.PosSemidef) (hL : 0 ≤ L) :
    mass (lower hK L) ≤ L * K.trace := by
  rw [mass_lower, trace_eigenvalues hK, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs with hi
  · exact mul_nonneg hL (hK.eigenvalues_nonneg i)
  · rw [sq]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt hi) (hK.eigenvalues_nonneg i)

theorem lower_step (hK : K.PosSemidef) (S : ℝ) (hL : 0 ≤ L) :
    mass (lower hK L) ≤ mass (lower hK S) + L * (upper hK S).trace := by
  rw [mass_lower, mass_lower, trace_upper, indices, sum_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hn := hK.eigenvalues_nonneg i
  split_ifs with hi hj
  · exact add_nonneg le_rfl (mul_nonneg hL hn)
  · exact add_nonneg (sq_nonneg _) (mul_nonneg hL le_rfl)
  · rw [zero_add, sq]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt hi) hn
  · rw [mul_zero, add_zero]

def shells (K : Matrix T T ℝ) (D : ℕ → Matrix T T ℝ) (L e : ℕ → ℝ) (n : ℕ) : ℝ :=
  4 * L 0 * K.trace + 16 * ∑ j ∈ range n, L (j+1) * size K (D j) (e j)

def loss (hK : K.PosSemidef) (S M : ℝ) : ℝ :=
  4 * mass (lower hK S) + 2 * M * (upper hK S).trace

variable {n : ℕ} {B : ℕ → Matrix T T ℝ} {F f : ℕ → ℝ} {M : ℝ}

theorem lower_le (hK : K.PosSemidef) (hn : ∀ j ≤ n, Scale K (B j) (F j) (f j)) :
    mass (lower hK (4 * F n)) ≤ shells K B F f n := by
  induction n with
  | zero =>
    simpa only [shells, range_zero, sum_empty, mul_zero, add_zero] using
      lower_initial hK (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (hn _ le_rfl).nonneg)
  | succ n ih =>
    have h1 := ih fun j hj => hn j (Nat.le_succ_of_le hj)
    have h2 := (hn n (Nat.le_succ _)).trace_le hK
    have hp := mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (hn _ le_rfl).nonneg
    refine (lower_step hK (4 * F n) hp).trans ?_
    refine (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hp)).trans_eq ?_
    rw [shells, shells, sum_range_succ]
    ring

theorem loss_le (hK : K.PosSemidef) (hn : ∀ j ≤ n, Scale K (B j) (F j) (f j)) (hM : 0 ≤ M) :
    loss hK (4 * F n) M ≤ 4 * shells K B F f n + 8 * M * size K (B n) (f n) := by
  refine add_le_add (mul_le_mul_of_nonneg_left (lower_le hK hn) (by norm_num)) ?_
  exact (mul_le_mul_of_nonneg_left ((hn n le_rfl).trace_le hK)
    (mul_nonneg zero_le_two hM)).trans_eq (by ring)

theorem loss_nonneg (hK : K.PosSemidef) (S : ℝ) (hM : 0 ≤ M) : 0 ≤ loss hK S M :=
  add_nonneg (mul_nonneg (by norm_num) (mass_nonneg _))
    (mul_nonneg (mul_nonneg zero_le_two hM) (upper_psd _ _).trace_nonneg)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
