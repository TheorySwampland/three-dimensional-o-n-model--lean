module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Error

/-! Within one class a nonnegative charge pays only the column
bound and the remainder norm. The error between different classes is
summable over all pairs of classes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Matrix Finset
open PhaseDiagram.Decay.Deficit.Schatten (eigenvector eigenvector_dot mulVec_eigenvector
  func func_congr func_mul func_mulVec func_transpose func_posSemidef func_add func_id
  func_one dot_func bessel_eigenvector posSemidef_transpose sum_eigenvector)

variable {T : Type} [Fintype T] [DecidableEq T] {K D : Matrix T T ℝ} {L e : ℝ}

namespace Split

variable {hK : K.PosSemidef} {M : ℝ}

theorem main_energy (P : Split hK M) {v : ℝ} (hv : 0 ≤ v) {c : T → ℝ} (hc : 0 ≤ c)
    (h : ∀ i, c i ≠ 0 → P.column i ≤ 4 * v) :
    energy (P.main *ᵥ c) ≤ 4 * v * (∑ i, c i)^2 := by
  have ht := test_eq (P.mainᵀ * P.main) (fun _ : Unit => c)
  simp only [Spectral.test, Fintype.sum_unique] at ht
  rw [energy_mulVec, ← ht, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hi : c i = 0
  · simp [hi]
  by_cases hj : c j = 0
  · simp [hj]
  have hs := (dot_sq_le (P.main.col i) (P.main.col j)).trans
    (mul_le_mul (h i hi) (h j hj) (P.column_nonneg j) (by positivity))
  have hp := le_of_sq_le_sq (hs.trans_eq (sq (4*v)).symm) (by positivity)
  rw [gram_col, mul_comm (4 * v)]
  exact mul_le_mul_of_nonneg_left hp (mul_nonneg (hc i) (hc j))

theorem quadratic (P : Split hK M) {v : ℝ} (hv : 0 ≤ v) {c : T → ℝ} (hc : 0 ≤ c)
    (h : ∀ i, c i ≠ 0 → P.column i ≤ 4 * v) :
    c ⬝ᵥ K *ᵥ c ≤ 8 * v * (∑ i, c i)^2 + 4 * M * ∑ i, c i^2 := by
  rw [← root_energy hK]
  conv_lhs => rw [← P.add, add_mulVec]
  refine (energy_add _ _).trans ?_
  have h1 := P.main_energy hv hc h
  have h2 : energy (P.rest *ᵥ c) ≤ 2 * M * ∑ i, c i^2 := P.small c
  linarith only [h1, h2]

omit [DecidableEq T] in
private theorem sum_switch {I : Type} (s : Finset I) (f : I → T → T → ℝ) :
    ∑ i, ∑ j, ∑ k ∈ s, f k i j = ∑ k ∈ s, ∑ i, ∑ j, f k i j := by
  rw [Finset.sum_comm (s := s)]
  exact sum_congr rfl fun i _ => Finset.sum_comm

theorem family_mass (hM : 0 ≤ M) (S : ℝ) (P : ℕ → Split hK M) (v : ℕ → ℝ)
    {m : ℕ} (bin : T → ℕ) (hb : ∀ i, bin i ≤ m) (hc : ∀ i, (P (bin i)).column i ≤ 4 * v (bin i)) :
    ∑ i, ∑ j, max (K i j - 4 * √(v (bin i) * v (bin j))) 0 ^ 2 ≤
      18 * (m + 1 : ℝ)^2 * loss hK S M := by
  let s := range (m + 1) ×ˢ range (m + 1)
  let f (k : ℕ × ℕ) (i j : T) := ((P k.1).error (P k.2) i j)^2
  refine le_trans (b := ∑ i, ∑ j, ∑ k ∈ s, f k i j) ?_ ?_
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have hij : (bin i, bin j) ∈ s :=
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hb i)),
        mem_range.mpr (Nat.lt_succ_of_le (hb j))⟩
    have hh : f (bin i, bin j) i j ≤ ∑ k ∈ s, f k i j :=
      single_le_sum (f := fun k => f k i j) (fun _ _ => sq_nonneg _) hij
    exact ((P (bin i)).entry_square_le (P (bin j)) (hc i) (hc j)).trans hh
  · rw [sum_switch s f]
    change ∑ k ∈ s, mass ((P k.1).error (P k.2)) ≤ _
    refine (sum_le_sum (s := s) fun k _ => (P k.1).error_mass (P k.2) hM S).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, show s = _ from rfl, card_product, card_range]
    push_cast
    ring

end Split

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
