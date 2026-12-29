module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dyadic propagation of the straight-arm loss

The recurrence transports an upper bound for the signed deficit.
Choose one constant for the starting scales and the geometric tail,
then use antitonicity just once at the requested length.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Set

private theorem factor : (2 : ℝ) ^ (1/8 : ℝ) ≤ 9/8 := by
  apply le_of_pow_le_pow_left₀ (show (8:ℕ) ≠ 0 by decide) (by norm_num)
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

/-- The power loss at the next finer scale can pay the contraction
from the preceding scale as well as the fresh local defect. -/
private theorem step {h C A z u v : ℝ} (hh : 0 < h) (hu : h ≤ 1)
    (hc : 4 ≤ C) (ha : 0 ≤ A)
    (hs : z ≤ u + 6*(u-v) + A * h ^ (1/5:ℝ))
    (hi : z - v ≤ C * A * (2*h) ^ (1/8:ℝ)) :
    z - u ≤ C * A * h ^ (1/8:ℝ) := by
  have hca : A ≤ C * A / 4 := by
    linarith only [mul_le_mul_of_nonneg_right hc ha]
  have hp := Real.rpow_nonneg hh.le (1/8:ℝ)
  have ht := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hu
    (by norm_num : (1/8:ℝ) ≤ 1/5)) ha
  rw [Real.mul_rpow zero_le_two hh.le] at hi
  have hn := mul_nonneg (show (0:ℝ) ≤ C by linarith only [hc]) ha
  linarith only [hs,hi,ht,mul_le_mul_of_nonneg_right hca hp,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right factor hp) hn]

theorem dyadic {h₀ : ℝ} (hh : 0 < h₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℝ → ℝ} {z A : ℝ},
      0 ≤ A → z ≤ A → (∀ v > (0:ℝ), 0 ≤ q v) → AntitoneOn q (Ioi 0) →
      (∀ n : ℕ, let h : ℝ := (1/2:ℝ)^n; h ≤ h₀ → z ≤ q (4*h) + 6*(q (4*h)-q (8*h)) + A * h ^ (1/5:ℝ)) →
      ∀ v ∈ Ioc (0:ℝ) 1, z - q v ≤ C * A * v ^ (1/8:ℝ) := by
  let C := max 4 (h₀ ^ (1/8:ℝ))⁻¹
  have hc : 4 ≤ C := le_max_left ..
  have hc₀ : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 4).trans hc
  refine ⟨C*(9/8), mul_nonneg hc₀ (by norm_num), ?_⟩
  intro q z A ha hz hq hm hs v hv
  have bound (n : ℕ) :
      z - q (4*((1/2:ℝ)^n)) ≤ C * A * ((1/2:ℝ)^n) ^ (1/8:ℝ) := by
    induction n with
    | zero =>
      rw [pow_zero,Real.one_rpow,mul_one (C*A)]
      exact (sub_le_self _ (hq _ (by norm_num))).trans (hz.trans
        (le_mul_of_one_le_left ha ((by norm_num : (1:ℝ) ≤ 4).trans hc)))
    | succ n ih =>
      let h := (1/2:ℝ)^(n+1)
      have hp : 0 < h := pow_pos (by norm_num) _
      by_cases hl : h ≤ h₀
      · have he : (1/2:ℝ)^n = 2*h := by unfold h; rw [pow_succ]; ring
        rw [he,show 4*(2*h) = 8*h by ring] at ih
        exact step hp (pow_le_one₀ (by norm_num) (by norm_num)) hc ha (hs (n+1) hl) ih
      have hi : 1 ≤ C * h^(1/8:ℝ) :=
        (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hp _)).mp
          ((inv_anti₀ (Real.rpow_pos_of_pos hh _) (Real.rpow_le_rpow hh.le
            (le_of_not_ge hl) (by norm_num))).trans (le_max_right ..))
      rw [mul_right_comm C]
      exact (sub_le_self _ (hq _ (mul_pos (by norm_num) hp))).trans
        (hz.trans (le_mul_of_one_le_left ha hi))
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near ((one_le_div hv.1).mpr hv.2) one_lt_two
  let h := (1/2:ℝ)^n
  have he : h = 1/(2:ℝ)^n := by unfold h; rw [div_pow,one_pow]
  have hp : 0 < h := by rw [he]; positivity
  have h₁ : v ≤ h := by
    rw [he,le_div_iff₀ (by positivity),mul_comm]
    exact (le_div_iff₀ hv.1).mp hl
  have h₂ : h ≤ 2*v := by
    rw [he,div_le_iff₀ (by positivity)]
    rw [pow_succ,div_lt_iff₀ hv.1] at hu
    exact hu.le.trans_eq (by ring)
  refine (sub_le_sub_left (hm hv.1 (show 0 < 4*h by positivity)
    (by linarith only [hp,h₁])) _).trans ((bound n).trans ?_)
  have ht := Real.rpow_le_rpow hp.le h₂ (by norm_num : (0:ℝ) ≤ 1/8)
  rw [Real.mul_rpow zero_le_two hv.1.le] at ht
  exact (mul_le_mul_of_nonneg_left
    (ht.trans (mul_le_mul_of_nonneg_right factor (Real.rpow_nonneg hv.1.le _)))
    (mul_nonneg hc₀ ha)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
