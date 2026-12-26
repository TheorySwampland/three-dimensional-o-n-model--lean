module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Frequency
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Kernel

/-! The linear hats for nullcone/diagram.md (5). We interpolate on each coordinate axis
separately. At each scale only two hats per axis can be active at a point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Finset
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)

variable {L x y : ℝ} {p q : Space} {j : ℤ}

def tent (x : ℝ) (j : ℤ) : ℝ := max (1 - |x - j|) 0

theorem tent_nonneg (x : ℝ) (j : ℤ) : 0 ≤ tent x j := le_max_right _ _

theorem tent_le (x : ℝ) (j : ℤ) : tent x j ≤ 1 :=
  max_le (sub_le_self _ (abs_nonneg _)) zero_le_one

theorem tent_sub (x y : ℝ) (j : ℤ) : |tent x j - tent y j| ≤ |x - y| := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_sub_cancel_right])

theorem tent_ne_zero (h : tent x j ≠ 0) : j = ⌊x⌋ ∨ j = ⌊x⌋ + 1 := by
  have h1 := (lt_max_iff.mp (lt_of_le_of_ne (tent_nonneg x j) (Ne.symm h))).resolve_right
    (lt_irrefl _)
  have h2 := abs_lt.mp (by linarith : |x - j| < 1)
  have h3 : (⌊x⌋ : ℝ) - 1 < j := by linarith [Int.floor_le x]
  have h4 : (j : ℝ) < (⌊x⌋ : ℝ) + 2 := by linarith [Int.lt_floor_add_one x]
  have h5 : ⌊x⌋ - 1 < j := by exact_mod_cast h3
  have h6 : j < ⌊x⌋ + 2 := by exact_mod_cast h4
  omega

theorem tent_far (h : 2 ≤ |x - y|) : ∃ j, 1 / 2 ≤ tent x j - tent y j := by
  let j := ⌊x + 1 / 2⌋
  have h1 : |x - j| ≤ 1 / 2 := by
    rw [abs_le]
    unfold j
    constructor <;> linarith [Int.floor_le (x + 1 / 2), Int.lt_floor_add_one (x + 1 / 2)]
  have h2 : 1 ≤ |y - j| := by
    have h3 := abs_sub (x - j) (y - j)
    rw [sub_sub_sub_cancel_right] at h3
    linarith
  refine ⟨j, ?_⟩
  rw [tent, tent, max_eq_right (sub_nonpos.mpr h2), sub_zero]
  exact le_trans (by linarith) (le_max_left _ _)

abbrev Tile := ℕ × Fin 3 × ℤ

/-- One coefficient on one coordinate axis at one scale. -/
def hat (p : Space) (t : Tile) :=
  ((2 : ℝ) ^ t.1)⁻¹ * tent (4 ^ t.1 * p t.2.1) t.2.2

theorem four_power (k : ℕ) : (4 : ℝ) ^ k = (2 ^ k : ℝ) ^ 2 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem hat_sub (p q : Space) (t : Tile) :
    |hat p t - hat q t| ≤ modulus ‖p - q‖ t.1 := by
  obtain ⟨k, i, j⟩ := t
  change |((2 : ℝ) ^ k)⁻¹ * tent (4 ^ k * p i) j -
    ((2 : ℝ) ^ k)⁻¹ * tent (4 ^ k * q i) j| ≤ modulus ‖p - q‖ k
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  refine le_min ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (tent_sub _ _ _) (by positivity)).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity), ← mul_assoc, four_power, sq,
      inv_mul_cancel_left₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (Tensor.abs_apply_le (p - q) i) (by positivity)
  · refine mul_le_of_le_one_right (by positivity) ?_
    rw [abs_le]
    constructor <;> linarith [tent_nonneg (4 ^ k * p i) j, tent_nonneg (4 ^ k * q i) j,
      tent_le (4 ^ k * p i) j, tent_le (4 ^ k * q i) j]

theorem hat_far (hL : 1 ≤ L) (hp : p ≠ q) (hd : ‖p - q‖ ≤ L) :
    ∃ t : Tile, √‖p - q‖ / (8 * L) ≤ |hat p t - hat q t| := by
  have hd0 : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  have hL0 := one_pos.trans_le hL
  obtain ⟨k, h1, h2⟩ := frequency hL hd0 hd
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i : Fin 3 => |(p - q) i|)
  have h3 : ‖p - q‖ ≤ 2 * |p i - q i| := Tensor.norm_le_of_apply (abs_nonneg _) hi
  have h4 := pow_le_pow_left₀ (by norm_num) h1 2
  rw [mul_pow, Real.sq_sqrt hd0.le, ← four_power] at h4
  have h5 : 2 ≤ |4 ^ k * p i - 4 ^ k * q i| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (4 : ℝ) ^ k)]
  obtain ⟨j, hj⟩ := tent_far h5
  refine ⟨(k, i, j), le_trans ?_ (le_abs_self _)⟩
  simp only [hat, ← mul_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (by positivity))
  rw [div_le_iff₀ (by positivity), mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
