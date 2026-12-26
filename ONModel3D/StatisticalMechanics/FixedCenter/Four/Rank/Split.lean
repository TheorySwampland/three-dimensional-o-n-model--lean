module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Shell

/-! Split the square root of the conditional covariance on its
input side. At each scale keep the small spectral part of the high-pass
operator in the bounded remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Matrix Finset
open PhaseDiagram.Decay.Deficit.Schatten (eigenvector eigenvector_dot mulVec_eigenvector
  func func_congr func_mul func_mulVec func_transpose func_posSemidef func_add func_id
  func_one dot_func bessel_eigenvector posSemidef_transpose sum_eigenvector)

variable {T : Type} [Fintype T] [DecidableEq T] {K D : Matrix T T ℝ} {L e : ℝ}

variable {M : ℝ}

/-- The map on the input side need only have norm at most two. The first
term of the decomposition is read by its column lengths. -/
structure Split (hK : K.PosSemidef) (M : ℝ) where
  filter : Matrix T T ℝ
  op : Op filter 4
  small : Op (root hK * filterᵀ) (2 * M)

namespace Split

variable {hK : K.PosSemidef} (P : Split hK M)

def rest := root hK * P.filterᵀ

def main := root hK - P.rest

def column (i : T) := energy (P.main.col i)

theorem add : P.main + P.rest = root hK := sub_add_cancel _ _

theorem column_nonneg (i : T) : 0 ≤ P.column i := energy_nonneg _

def last (hK : K.PosSemidef) (hM : 0 ≤ M) : Split hK M where
  filter := 0
  op := by
    intro v
    have hv := energy_nonneg v
    simpa only [zero_mulVec, show energy (0 : T → ℝ) = 0 from by simp [energy]]
      using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hv)
  small := by
    intro v
    simp only [transpose_zero, Matrix.mul_zero, zero_mulVec,
      show energy (0 : T → ℝ) = 0 from by simp [energy]]
    exact mul_nonneg (mul_nonneg zero_le_two hM) (energy_nonneg _)

theorem last_column (hK : K.PosSemidef) (hM : 0 ≤ M) (i : T) : (last hK hM).column i = K i i := by
  simp only [column, main, rest, last, transpose_zero, Matrix.mul_zero, sub_zero, root_col]

end Split

namespace Scale

variable (h : Scale K D L e) (hK : K.PosSemidef) (hm : L ≤ M)

def split (h : Scale K D L e) (hK : K.PosSemidef) (hm : L ≤ M) : Split hK M where
  filter := kept (compressed hK D) (2 * L) * D
  op := by
    have hd : Op D 4 := h.norm
    simpa only [one_mul] using (kept_op (compressed hK D) (2 * L)).mul hd zero_le_one
  small := by
    intro v
    rw [transpose_mul, kept_symm, ← Matrix.mul_assoc, energy_mulVec, transpose_mul, kept_symm,
      Matrix.mul_assoc, ← Matrix.mul_assoc (root hK * Dᵀ)ᵀ, compress_gram,
      ← Matrix.mul_assoc, kept_compress]
    exact (lower_le_op _ (mul_nonneg zero_le_two h.nonneg) v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm zero_le_two) (energy_nonneg _))

def excess (hK : K.PosSemidef) (D : Matrix T T ℝ) (L : ℝ) :=
  root hK * Dᵀ * removed (compressed hK D) (2 * L)

theorem excess_mass (h : Scale K D L e) : mass (excess hK D L) ≤ 2 * e := by
  rw [mass_eq, excess, transpose_mul, removed_symm, Matrix.mul_assoc,
    ← Matrix.mul_assoc (root hK * Dᵀ)ᵀ, compress_gram, ← Matrix.mul_assoc, removed_compress]
  exact upper_trace _ h.bound

theorem main_eq (h : Scale K D L e) :
    (h.split hK hm).main = root hK * (1 - D)ᵀ + excess hK D L := by
  rw [Split.main, sub_eq_iff_eq_add]
  change _ = _ + root hK * (kept (compressed hK D) (2 * L) * D)ᵀ
  rw [excess, transpose_mul, kept_symm, ← Matrix.mul_assoc, add_assoc, ← Matrix.mul_add,
    add_comm (removed _ _), kept_add_removed, Matrix.mul_one, ← Matrix.mul_add,
    transpose_sub, transpose_one, sub_add_cancel, Matrix.mul_one]

theorem column_le (h : Scale K D L e) (i : T) :
    (h.split hK hm).column i ≤ 2 * low K D i + 2 * energy ((excess hK D L).col i) := by
  rw [Split.column, h.main_eq hK hm]
  exact (energy_add ((root hK * (1 - D)ᵀ).col i) ((excess hK D L).col i)).trans_eq
    (by rw [low_energy])

theorem tail_le (h : Scale K D L e) (v : ℝ) :
    ∑ i, max ((h.split hK hm).column i - 2 * v) 0 ≤ 2 * lowTail K D v + 4 * e := by
  refine le_trans ?_ (show 2 * lowTail K D v + 2 * mass (excess hK D L) ≤ _ from
    add_le_add le_rfl ((mul_le_mul_of_nonneg_left (h.excess_mass hK) zero_le_two).trans_eq
      (by ring)))
  rw [lowTail, mass_col, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => max_le ?_ ?_
  · linarith only [h.column_le hK hm i, le_max_left (low K D i - v) 0]
  · exact add_nonneg (mul_nonneg zero_le_two (le_max_right _ _))
      (mul_nonneg zero_le_two (energy_nonneg _))

end Scale

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
