module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Height
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Sieve
import Mathlib.Tactic

/-! In the half-open frequency box a nonconstant character has a
one-step increment bounded below by its height in units of the longest period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (wind character step step_zero step_one step_two
  wind_comm wind_zero norm_one_sub_phase)

variable {L : ℕ+} {r : ℕ} {k : Frequency}

theorem height_coordinate (hne : k ≠ 0) :
    height k = |(k.1 : ℝ)| ∨ height k = |(k.2 0 : ℝ)| ∨ height k = |(k.2 1 : ℝ)| := by
  have h : 1 ≤ max |(k.1 : ℝ)| (max |(k.2 0 : ℝ)| |(k.2 1 : ℝ)|) := by
    by_contra! ha
    rw [max_lt_iff, max_lt_iff] at ha
    have hz (j : ℤ) (hj : |(j : ℝ)| < 1) : j = 0 := by
      have h' : |j| < 1 := by exact_mod_cast hj
      rw [abs_lt] at h'
      omega
    refine hne (Prod.ext (hz _ ha.1) ?_)
    funext i
    fin_cases i
    · exact hz _ ha.2.1
    exact hz _ ha.2.2
  rw [height, max_eq_right h]
  rcases max_choice |(k.1 : ℝ)| (max |(k.2 0 : ℝ)| |(k.2 1 : ℝ)|) with he | he
  · exact .inl he
  rw [he]
  exact .inr (max_choice _ _)

theorem wind_lower {n : ℕ} [NeZero n] {j : ℤ}
    (hj : -(n : ℤ) ≤ 2 * j ∧ 2 * j < n) :
    |(j : ℝ)| ≤ n * ‖wind (j : ZMod n) 1 - 1‖ := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hp := Real.pi_pos
  have ha : 2 * |(j : ℝ)| ≤ n := by
    have hi : 2 * |j| ≤ (n : ℤ) := by
      rw [abs_eq_max_neg]
      omega
    exact_mod_cast hi
  have hφ : |2 * Real.pi * (j : ℝ) / n| ≤ Real.pi := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos two_pos hp), abs_of_pos hn, div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_left ha hp.le]
  have he : wind (j : ZMod n) 1 =
      FixedCenter.Large.Spectrum.phase (2 * Real.pi * (j : ℝ) / n) := by
    rw [wind, mul_one, ZMod.stdAddChar_coe, FixedCenter.Large.Spectrum.phase]
    congr 1
    push_cast
    ring
  have hb := norm_one_sub_phase hφ
  rw [abs_div, abs_mul, abs_of_pos (mul_pos two_pos hp), abs_of_pos hn] at hb
  rw [he, norm_sub_rev]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hn.le)
  field_simp
  linarith only [abs_nonneg (j : ℝ)]

theorem height_step [NeZero r] (hk : fundamental L r k) (hne : k ≠ 0) :
    ∃ d : Fin 3, height k ≤ (r : ℝ) * L.val *
      ‖phase L r k (step (prismMap (r * L.val) L.val) d) - 1‖ := by
  have hl : (L.val : ℝ) ≤ (r : ℝ) * L.val := by
    exact_mod_cast Nat.le_mul_of_pos_left L.val (NeZero.pos r)
  rcases height_coordinate hne with ht | hx | hy
  · refine ⟨0, ?_⟩
    simp only [ht, step_zero, phase, character, residue, wind_comm _ 0, wind_zero, mul_one]
    rw [← Nat.cast_mul]
    exact wind_lower hk.1
  · refine ⟨1, ?_⟩
    simp only [hx, step_one, phase, character, residue, wind_comm _ 0, wind_zero, mul_one, one_mul]
    exact (wind_lower (hk.2 _ rfl 0)).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  · refine ⟨2, ?_⟩
    simp only [hy, step_two, phase, character, residue, wind_comm _ 0, wind_zero, one_mul]
    exact (wind_lower (hk.2 _ rfl 1)).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
