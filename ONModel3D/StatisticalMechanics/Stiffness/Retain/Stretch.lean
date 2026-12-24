module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Stretched exponentials with the exponent one quarter absorb every power, and
their sum over dyadic scales is bounded by the first term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open Filter
open scoped Topology

variable {c s : ℝ}

/-- The stretched exponential of a length. -/
def stretch (c s : ℝ) : ℝ := Real.exp (-(c * s ^ (1/4 : ℝ)))

theorem stretch_pos (c s : ℝ) : 0 < stretch c s := Real.exp_pos _

theorem stretch_le_one (hc : 0 ≤ c) (hs : 0 ≤ s) : stretch c s ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc (Real.rpow_nonneg hs _)))

theorem stretch_anti (hc : 0 ≤ c) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    stretch c t ≤ stretch c s :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hs h (by norm_num)) hc))

theorem stretch_half (c s : ℝ) : stretch c s = stretch (c/2) s * stretch (c/2) s := by
  rw [stretch, stretch, ← Real.exp_add]
  congr 1
  ring

/-- Half of the rate pays for a power. -/
theorem exists_stretch_pow (hc : 0 < c) (m : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℝ, 0 ≤ s →
    s ^ m * stretch c s ≤ K * stretch (c/2) s := by
  let K := ((4*m).factorial : ℝ) * (2/c) ^ (4*m)
  refine ⟨max 1 K, le_max_left _ _, fun s hs => ?_⟩
  let t := s ^ (1/4 : ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg hs _
  have hst : s ^ m = t ^ (4*m) := by
    rw [pow_mul]
    congr 1
    have : t ^ 4 = s ^ ((1/4 : ℝ) * (4:ℕ)) := (Real.rpow_mul_natCast hs _ _).symm
    rw [this]
    norm_num
  have h := Real.pow_div_factorial_le_exp (c/2 * t) (by positivity) (4*m)
  have h1 : t ^ (4*m) ≤ K * Real.exp (c/2 * t) := by
    rw [div_le_iff₀ (by positivity), mul_pow] at h
    calc
      _ = (2/c) ^ (4*m) * ((c/2) ^ (4*m) * t ^ (4*m)) := by
        rw [← mul_assoc, ← mul_pow, show 2/c * (c/2) = 1 by field_simp, one_pow, one_mul]
      _ ≤ (2/c) ^ (4*m) * (Real.exp (c/2 * t) * (4*m).factorial) := by gcongr
      _ = _ := by simp only [K]; ring
  rw [stretch_half c s, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (stretch_pos _ _).le
  rw [hst]
  refine (mul_le_mul_of_nonneg_right h1 (stretch_pos _ _).le).trans (le_of_eq_of_le ?_
    (le_max_right _ _))
  rw [stretch, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem stretch_zero (c : ℝ) : stretch c 0 = 1 := by
  rw [stretch, Real.zero_rpow (by norm_num), mul_zero, neg_zero, Real.exp_zero]

/-- A bounded change of the length costs a constant. -/
theorem stretch_sub (hc : 0 ≤ c) (l m : ℕ) :
    stretch c ((l - m : ℕ) : ℝ) ≤ Real.exp (c * m) * stretch c l := by
  rw [stretch, stretch, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (l:ℝ) ≤ ((l - m : ℕ) : ℝ) + m := by exact_mod_cast (by omega : l ≤ l - m + m)
  have h0 := NNReal.rpow_add_le_add_rpow (p := 1/4) ((l - m : ℕ) : NNReal) (m : NNReal)
    (by norm_num) (by norm_num)
  have h0' : (((l - m : ℕ) : ℝ) + m) ^ (1/4 : ℝ) ≤
      ((l - m : ℕ) : ℝ) ^ (1/4 : ℝ) + (m:ℝ) ^ (1/4 : ℝ) := by exact_mod_cast h0
  have h2 : (l:ℝ) ^ (1/4 : ℝ) ≤ ((l - m : ℕ) : ℝ) ^ (1/4 : ℝ) + (m:ℝ) ^ (1/4 : ℝ) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg l) h1 (by norm_num)).trans
      h0'
  have h3 : (m:ℝ) ^ (1/4 : ℝ) ≤ m := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    · have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
      exact (Real.rpow_le_rpow_of_exponent_le hm' (by norm_num)).trans_eq (Real.rpow_one _)
  have h4 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right h3 _)) hc
  linarith only [h4]

theorem tendsto_stretch (hc : 0 < c) : Tendsto (fun l : ℕ => stretch c l) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
  exact ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop hc

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
