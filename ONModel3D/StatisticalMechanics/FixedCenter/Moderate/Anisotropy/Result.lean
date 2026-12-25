module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Estimate
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Scale
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Result
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! The planar anisotropy inside the easy plane is at most of the order of the
cube root of the anisotropy and the square of the field,
critical-state/work/moderate.md, section three, item 7. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy

open Filter MeasureTheory LeeYang PhaseDiagram
open scoped Topology

variable {N : ℕ+} {β : ℝ} {a b c : Fin N}


/-- The estimate at the best scale, with an error which vanishes in the limit of large tori. -/
theorem anisotropy_le (hβ : 0 < β) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (h s : ℝ), 0 < h → 0 ≤ s → s ≤ 1 →
      mean (dyadicAction β a b k s h)
          (fun σ => (σ (.inr 0)).val b ^ 2 - (σ (.inr 0)).val c ^ 2) ≤
        C * (s ^ (1/3 : ℝ) + h ^ 2) + (C + 16 / h) / 2 ^ k := by
  obtain ⟨C, hC, hD, _⟩ := Domination.domination hβ hab
  obtain ⟨B, hB, hK⟩ := blockBound
  have hCB : 0 < C * B := mul_pos hC hB
  refine ⟨288 * (C * B) + 1368 + 3456 * Real.exp 2, by positivity, fun k h s hh hs hs1 => ?_⟩
  obtain ⟨i, hi, h1, h2⟩ := exists_scale hs hs1 (k + 2)
  obtain ⟨K, hK1, hK2⟩ := hK k i hi
  have he := estimate hβ.le hC (hD b) hab hca hcb hs hs1 hh (B := B * 4 ^ i) (D := B / 2 ^ i)
    (by positivity) hK1 hK2
  refine he.trans ?_
  set q := s ^ (1/3 : ℝ)
  have hq : 0 ≤ q := Real.rpow_nonneg hs _
  have hsq : s ≤ q := by
    have h3 := Real.rpow_le_rpow_of_exponent_ge' hs hs1 (z := 1/3) (by norm_num)
      (show (1/3 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h3
  have hs2 : s ^ 2 ≤ q := (by nlinarith : s ^ 2 ≤ s).trans hsq
  have hp : (0:ℝ) < 2 ^ k := by positivity
  have h3 : 1 / (2:ℝ) ^ (k + 2) ≤ 1 / 2 ^ k :=
    one_div_le_one_div_of_le hp (pow_le_pow_right₀ one_le_two (Nat.le_add_right k 2))
  have h4 : 16 / (h * Fintype.card (DyadicTorus k)) ≤ 16 / h / 2 ^ k := by
    rw [div_div]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left ?_ hh.le)
    rw [card_torus]
    calc (2:ℝ) ^ k ≤ 2 ^ (k + 2) := pow_le_pow_right₀ one_le_two (Nat.le_add_right k 2)
      _ ≤ _ := le_self_pow₀ (one_le_pow₀ one_le_two) (by norm_num)
  have h5 : 96 * C * (B * 4 ^ i) * s ≤ 96 * (C * B) * q :=
    (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 96 * (C * B) by positivity)).trans_eq' (by ring)
  have h6 : 96 * C * (B / 2 ^ i) ≤ 96 * (C * B) * (2 * q + 1 / 2 ^ k) :=
    (mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right h3 _))
      (show 0 ≤ 96 * (C * B) by positivity)).trans_eq' (by ring)
  have h7 : 576 * (h + s) ^ 2 ≤ 1152 * h ^ 2 + 1152 * q := by
    nlinarith [sq_nonneg (h - s)]
  have h8 : 3456 * Real.exp 2 * s ≤ 3456 * Real.exp 2 * q :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have h9 : 0 ≤ (1368 + 3456 * Real.exp 2 + 192 * (C * B)) * (1 / (2:ℝ) ^ k) := by positivity
  have h10 : 0 ≤ (288 * (C * B) + 3456 * Real.exp 2) * h ^ 2 := by positivity
  rw [add_div, div_eq_mul_one_div (288 * (C * B) + 1368 + 3456 * Real.exp 2)]
  nlinarith

/-- The bound of the anisotropy which is used in the estimate of the variance. -/
theorem anisotropyBound (hβ : 0 < β) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    AnisotropyBound (a := a) (b := b) β c := by
  obtain ⟨C, hC, h⟩ := anisotropy_le hβ hab hca hcb
  refine ⟨C, hC, fun h₀ ε hh₀ hε => ?_⟩
  have ht : Tendsto (fun k : ℕ => (C + 16 / h₀) / (2:ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  filter_upwards [ht.eventually_le_const hε] with k hk t ht s hs
  have hp : 0 < t := hh₀.trans_le ht.1
  refine (h k t s hp hs.1 hs.2).trans (add_le_add_right (le_trans ?_ hk) _)
  exact div_le_div_of_nonneg_right (add_le_add_right
    (div_le_div_of_nonneg_left (by norm_num) hh₀ ht.1) _) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy
end
