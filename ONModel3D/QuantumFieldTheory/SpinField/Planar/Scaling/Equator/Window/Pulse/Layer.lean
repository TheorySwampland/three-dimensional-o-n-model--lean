module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the cost of the interior layers of one repeated word.
The same integer exponent chooses an admissible dyadic width for
every layer. Only the cost on dyadic widths is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Layer

open Real

def span (j : ℕ) : ℝ := 2 * 2 ^ j

def width (m : ℤ) (j : ℕ) : ℝ := (2 : ℝ) ^ m * span j

def fee (G : ℝ → ℝ) (ε T : ℝ) (m : ℤ) (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), (ε + span j / T) * G (width m j) / width m j

variable {ε T K : ℝ} {G : ℝ → ℝ} {m : ℤ}

theorem span_pos (j : ℕ) : 0 < span j := by unfold span; positivity

theorem width_eq (m : ℤ) (j : ℕ) : width m j = 2 * (2 : ℝ) ^ (m + j) := by
  rw [width, span, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  ring

/-- Choose the largest power of two below the allowed relative width. -/
theorem choose_width (hε : 0 < ε) (hsmall : ε < 1 / 4) :
    ∃ m : ℤ, (2 : ℝ)^m ≤ √(ε / (2 - ε)) ∧ √ε ≤ 4 * (2 : ℝ)^m := by
  have hpos : 0 < 2 - ε := by linarith
  have hη := div_pos hε hpos
  obtain ⟨m, hm, hm'⟩ := exists_mem_Ico_zpow (sqrt_pos.mpr hη) (by norm_num : (1 : ℝ) < 2)
  refine ⟨m, hm, ?_⟩
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at hm'
  have hroot : √ε ≤ 2 * √(ε / (2 - ε)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt hε.le, mul_pow, sq_sqrt hη.le, ← mul_div_assoc]
    exact (le_div_iff₀ hpos).mpr (by nlinarith)
  linarith only [hm', hroot]

private theorem reciprocal (n : ℕ) : (∑ j ∈ Finset.range n, 1 / span j) ≤ 1 := by
  have hr : (1 / 2 : ℝ) < 1 := by norm_num
  have hp : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hs := (summable_geometric_of_lt_one hp hr).sum_le_tsum
    (Finset.range n) (fun _ _ => pow_nonneg hp _)
  rw [tsum_geometric_of_lt_one hp hr] at hs
  have he (j : ℕ) : 1 / span j = 1 / 2 * (1 / 2 : ℝ)^j := by
    simp only [span, one_div, mul_inv, inv_pow]
  simp_rw [he]
  rw [← Finset.mul_sum]
  linarith only [hs]

private theorem item (hε : 0 < ε) (hT : 0 < T) (hK : 0 ≤ K)
    (hg : ∀ i : ℤ, G (2 * 2 ^ i) ≤ K) (hm : √ε ≤ 4 * (2 : ℝ)^m) (j : ℕ) :
    (ε + span j / T) * G (width m j) / width m j ≤
      4 * K * (√ε * (1 / span j) + 1 / (T * √ε)) := by
  have hj := span_pos j
  have hr := sqrt_pos.mpr hε
  have hwidth : √ε / 4 * span j ≤ width m j :=
    mul_le_mul_of_nonneg_right (by linarith only [hm]) hj.le
  have hfee : G (width m j) ≤ K := by rw [width_eq]; exact hg _
  calc
    _ ≤ (ε + span j / T) * K / width m j :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfee (by positivity))
        ((by positivity : (0 : ℝ) ≤ √ε / 4 * span j).trans hwidth)
    _ ≤ (ε + span j / T) * K / (√ε / 4 * span j) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hwidth
    _ = _ := by
      field_simp
      nlinarith only [congrArg (fun x => K * T * x) (sq_sqrt hε.le), sq_sqrt hε.le]

/-- The first part of the loss is independent of the number of layers.
The other part is proportional to the number of layers divided by T. -/
theorem fee_le (hε : 0 < ε) (hT : 0 < T) (hK : 0 ≤ K)
    (hg : ∀ i : ℤ, G (2 * 2 ^ i) ≤ K) (hm : √ε ≤ 4 * (2 : ℝ)^m) (J : ℕ) :
    fee G ε T m J ≤ 4 * K * (√ε + ((J : ℝ) + 1) / (T * √ε)) := by
  refine (Finset.sum_le_sum (s := Finset.range (J+1)) (fun j _ => item hε hT hK hg hm j)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_one]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_of_le_one_right (sqrt_nonneg ε) (reciprocal _)) le_rfl) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Layer
end
