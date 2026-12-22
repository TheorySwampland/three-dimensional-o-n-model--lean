module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Dyadic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The square roots of the *observed* box ratios in growth/long.md.
Depths count down from the outer dyadic exponent v. Only the upper
sliding estimate is used between two internal radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget

/-- Depth j represents the radius 2^(v-j). -/
def rootMass (X : ℕ → ℝ) (v j : ℕ) : ℝ :=
  Real.sqrt (X (2 ^ (v - j)) / X (2 ^ v))

/-- The envelope in (4), without the constant prefactor. -/
def profile (X : ℕ → ℝ) (v : ℕ) (ξ : ℝ) (ℓ j : ℕ) : ℝ :=
  (2 : ℝ) ^ (ξ * j + ℓ) * rootMass X v j

variable {X : ℕ → ℝ} {C ξ : ℝ} {v j h ℓ m t D : ℕ}

theorem rootMass_pos (hX : ∀ n, 0 < X n) (v j : ℕ) : 0 < rootMass X v j :=
  Real.sqrt_pos.mpr (div_pos (hX _) (hX _))

theorem rootMass_zero (hX : ∀ n, 0 < X n) (v : ℕ) : rootMass X v 0 = 1 := by
  rw [rootMass, Nat.sub_zero, div_self (hX _).ne', Real.sqrt_one]

theorem profile_pos (hX : ∀ n, 0 < X n) (v : ℕ) (ξ : ℝ) (ℓ j : ℕ) :
    0 < profile X v ξ ℓ j :=
  mul_pos (by positivity) (rootMass_pos hX _ _)

theorem logb_rootMass (hX : ∀ n, 0 < X n) (v j : ℕ) :
    Real.logb 2 (rootMass X v j) = (dyadicLog X (v - j) - dyadicLog X v) / 2 := by
  rw [rootMass, Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (div_pos (hX _) (hX _)),
    ← dyadicLog_sub hX]
  ring

/-- The two radii can both lie strictly inside the record. -/
theorem rootMass_le (hX : ∀ n, 0 < X n) (hg : Growth (dyadicLog X) C)
    (hhj : h ≤ j) (hjv : j ≤ v) :
    rootMass X v h ≤ (2 : ℝ) ^ ((j : ℝ) - h + C / 2) * rootMass X v j := by
  have hs := hg (Nat.sub_le_sub_left hhj v)
  rw [Nat.cast_sub (hhj.trans hjv), Nat.cast_sub hjv] at hs
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (rootMass_pos hX _ _)
    (mul_pos (by positivity) (rootMass_pos hX _ _))).mp
  rw [Real.logb_mul (by positivity) (rootMass_pos hX _ _).ne',
    Real.logb_rpow (by norm_num) (by norm_num), logb_rootMass hX, logb_rootMass hX]
  linarith only [hs]

theorem rootMass_lower (hX : ∀ n, 0 < X n) (hg : Growth (dyadicLog X) C)
    (hjv : j ≤ v) :
    1 ≤ (2 : ℝ) ^ ((j : ℝ) + C / 2) * rootMass X v j := by
  simpa only [rootMass_zero hX, Nat.cast_zero, sub_zero] using
    rootMass_le hX hg (Nat.zero_le _) hjv

/-- The first ℓ+3 levels need only a bound on total local mass. -/
theorem small_le_profile (hX : ∀ n, 0 < X n) (hg : Growth (dyadicLog X) C)
    (hξ : 0 ≤ ξ) (hjv : j ≤ v) (hj : j ≤ ℓ + 3) :
    1 ≤ (2 : ℝ) ^ (3 + C / 2) * profile X v ξ ℓ j := by
  have hb : (j : ℝ) ≤ ℓ + 3 := by exact_mod_cast hj
  rw [profile, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact (rootMass_lower hX hg hjv).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [hb, mul_nonneg hξ (Nat.cast_nonneg (α := ℝ) j)]))
    (rootMass_pos hX _ _).le)

/-- The cone estimate stops at depth j-ℓ. Passing to j uses the
actual growth on this last piece. -/
theorem cone_le_profile (hX : ∀ n, 0 < X n) (hg : Growth (dyadicLog X) C)
    (hξ : 0 ≤ ξ) (hℓ : ℓ ≤ j) (hjv : j ≤ v) :
    (2 : ℝ) ^ (ξ * ↑(j - ℓ)) * rootMass X v (j - ℓ) ≤
      (2 : ℝ) ^ (C / 2) * profile X v ξ ℓ j := by
  refine (mul_le_mul_of_nonneg_left (rootMass_le hX hg (Nat.sub_le j ℓ) hjv)
    (by positivity : 0 ≤ (2 : ℝ) ^ (ξ * ↑(j - ℓ)))).trans ?_
  rw [profile, ← mul_assoc, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Nat.cast_sub hℓ]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith only [mul_nonneg hξ (Nat.cast_nonneg (α := ℝ) ℓ)])) (rootMass_pos hX _ _).le

/-- For d = 2^t r_j the coarser screen has index h = j-t-D,
truncated at zero. This accounts for all shells mapped to index zero
without requiring their number to be one. -/
theorem shell_le_profile (hX : ∀ n, 0 < X n) (hg : Growth (dyadicLog X) C)
    (hξ : 0 ≤ ξ) (hjv : j ≤ v) (ht : t ≤ j) (D ℓ : ℕ) :
    (2 : ℝ) ^ (-(t : ℝ)) * profile X v ξ ℓ (j - t - D) ≤
      (2 : ℝ) ^ ((D : ℝ) + C / 2) * ((2 : ℝ) ^ (-ξ)) ^ t * profile X v ξ ℓ j := by
  let i := j - t - D
  have hi : i ≤ j := by unfold i; omega
  have hlo : (j : ℝ) ≤ i + t + D := by exact_mod_cast (show j ≤ i + t + D by unfold i; omega)
  have hhi : (i : ℝ) + t ≤ j := by exact_mod_cast (show i + t ≤ j by unfold i; omega)
  have hd := mul_le_mul_of_nonneg_left hhi hξ
  unfold profile
  rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (rootMass_le hX hg hi hjv) (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_right _ (rootMass_pos hX _ _).le
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold i at *
  linarith only [hd, hlo]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
