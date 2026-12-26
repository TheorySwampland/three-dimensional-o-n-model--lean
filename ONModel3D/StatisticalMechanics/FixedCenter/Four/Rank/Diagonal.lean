module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Split

/-! The trace on the upper eigenspace controls the sum of the
diagonal excesses. In the filtered term only the dimension of this space
enters, even when the blocks are not orthogonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Matrix Finset
open PhaseDiagram.Decay.Deficit.Schatten (eigenvector eigenvector_dot mulVec_eigenvector
  func func_congr func_mul func_mulVec func_transpose func_posSemidef func_add func_id
  func_one dot_func bessel_eigenvector posSemidef_transpose sum_eigenvector)

variable {T : Type} [Fintype T] [DecidableEq T] {K D : Matrix T T ℝ} {L e : ℝ}

variable {hK : K.PosSemidef} {M : ℝ}

theorem Split.removed_mass (P : Split hK M) (hM : 0 ≤ M) (S : ℝ) :
    mass (removed hK S * P.rest) ≤ 2 * M * (indices hK S).card := by
  have hr : Op P.restᵀ (2 * M) := P.small.transpose (mul_nonneg zero_le_two hM)
  rw [← mass_transpose, transpose_mul, removed_symm, mass_basis hK.isHermitian,
    mul_comm (2 * M), ← nsmul_eq_mul, ← Finset.sum_const, indices, sum_filter]
  refine sum_le_sum fun i _ => ?_
  rw [← mulVec_mulVec, removed, func_mulVec]
  split_ifs
  · rw [one_smul]
    exact (hr _).trans_eq (by rw [energy_eigenvector, mul_one])
  · simp [energy]

theorem Split.upper_diag (P : Split hK M) (S : ℝ) (i : T) :
    upper hK S i i ≤ 2 * P.column i + 2 * energy ((removed hK S * P.rest).col i) := by
  rw [← upper_root, ← energy_col]
  conv_lhs => rw [← P.add, Matrix.mul_add]
  refine (energy_add ((removed hK S * P.main).col i) ((removed hK S * P.rest).col i)).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((removed_op hK S (P.main.col i)).trans_eq (one_mul _)) zero_le_two) le_rfl

theorem Scale.diagonal_le (h : Scale K D L e) (hK : K.PosSemidef) (S v : ℝ) :
    ∑ i, max (upper hK S i i - 4 * v) 0 ≤
      4 * lowTail K D v + 8 * e + 4 * L * (indices hK S).card := by
  let P := h.split hK le_rfl
  have h1 : (∑ i, max (P.column i - 2 * v) 0) ≤ 2 * lowTail K D v + 4 * e :=
    h.tail_le hK le_rfl v
  have h2 := P.removed_mass h.nonneg S
  refine le_trans (b := 2 * (∑ i, max (P.column i - 2 * v) 0) +
      2 * mass (removed hK S * P.rest)) ?_ (by linarith only [h1, h2])
  rw [mass_col, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => max_le ?_ ?_
  · linarith only [P.upper_diag S i, le_max_left (P.column i - 2 * v) 0]
  · exact add_nonneg (mul_nonneg zero_le_two (le_max_right _ _))
      (mul_nonneg zero_le_two (energy_nonneg _))

private theorem square_steps {x : ℝ} (hx : 0 ≤ x) {n : ℕ} {v : ℕ → ℝ}
    (hv : ∀ j ≤ n, 0 ≤ v j) (hxn : x ≤ 8 * v n) :
    x^2 ≤ (8 * v 0)^2 + ∑ j ∈ range n, 16 * v (j+1) * max (x - 4 * v j) 0 := by
  induction n with
  | zero => simpa using pow_le_pow_left₀ hx hxn 2
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc]
    rcases le_total x (8 * v n) with hh | hh
    · exact (ih (fun j hj => hv j (Nat.le_succ_of_le hj)) hh).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (hv _ le_rfl))
          (le_max_right _ _)))
    · have hm : 0 ≤ (8 * v 0)^2 + ∑ j ∈ range n, 16 * v (j+1) * max (x - 4 * v j) 0 :=
        add_nonneg (sq_nonneg _) (sum_nonneg fun j hj =>
          mul_nonneg (mul_nonneg (by norm_num) (hv _ (by have := mem_range.mp hj; omega)))
            (le_max_right _ _))
      refine (le_add_of_nonneg_left hm).trans' ?_
      rw [sq]
      have h : x ≤ 2 * max (x - 4 * v n) 0 := by linarith only [le_max_left (x - 4 * v n) 0, hh]
      exact (mul_le_mul hxn h hx (hx.trans hxn)).trans_eq (by ring)

theorem diagonal_square (hK : K.PosSemidef) (hd : ∀ i, K i i ≤ 1) (S : ℝ)
    {n : ℕ} {v : ℕ → ℝ} (hv : ∀ j ≤ n, 0 ≤ v j) (hlast : 1 ≤ 8 * v n)
    {B : ℕ → Matrix T T ℝ} {F f : ℕ → ℝ} (hs : ∀ j < n, Scale K (B j) (F j) (f j)) :
    ∑ i, upper hK S i i ^ 2 ≤ (8 * v 0)^2 * Fintype.card T +
      ∑ j ∈ range n, 16 * v (j+1) *
        (4 * lowTail K (B j) (v j) + 8 * f j + 4 * F j * (indices hK S).card) := by
  refine (sum_le_sum fun i _ => square_steps ((upper_psd hK S).diag_nonneg (i := i)) hv
    ((upper_diag_le hK S i).trans ((hd i).trans hlast))).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_comm (Fintype.card T : ℝ),
    Finset.sum_comm]
  refine add_le_add le_rfl (sum_le_sum fun j hj => ?_)
  rw [← Finset.mul_sum]
  have hj' := mem_range.mp hj
  exact mul_le_mul_of_nonneg_left ((hs _ hj').diagonal_le hK S (v j))
    (mul_nonneg (by norm_num) (hv _ hj'))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
