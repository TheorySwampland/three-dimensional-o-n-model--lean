module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Thin.Frame

/-! The enlarged width powers absorb all constants at high order and the coarse rank at order three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset

variable {A ε c B C : ℝ} {R r n t : ℕ} {p : ℤ}

namespace Mesh

variable (M : Mesh A R r p ε)

theorem thickness_power {x : ℝ} (hx : 0 ≤ x) :
    M.thickness^x ≤ (r:ℝ)^(-(A-4)*x) := by
  rw [Real.rpow_mul (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow M.thickness_pos.le M.width_upper hx

theorem thickness_exception (hc : 0 < c) (n t : ℕ) :
    M.thickness^(c*n - B*t) ≤ (r:ℝ)^(-(A-4)*(c*n) + (A+2)*(|B| * t)) := by
  rw [sub_eq_add_neg, Real.rpow_add M.thickness_pos, Real.rpow_neg M.thickness_pos.le,
    ← Real.inv_rpow M.thickness_pos.le]
  have hw := M.thickness_pos
  refine exp_mul M.scales.r_pos (M.thickness_power (by positivity)) ?_ (by positivity) le_rfl
  have hu := inv_anti₀ (by have := M.scales.r_pos; positivity) M.width_lower
  rw [Real.rpow_neg (Nat.cast_nonneg _), inv_inv] at hu
  rw [Real.rpow_mul (Nat.cast_nonneg _)]
  refine (Real.rpow_le_rpow_of_exponent_le (one_le_inv₀ M.thickness_pos |>.mpr M.width_range.2)
    (mul_le_mul_of_nonneg_right (le_abs_self B) (Nat.cast_nonneg t))).trans ?_
  exact Real.rpow_le_rpow (inv_nonneg.mpr M.thickness_pos.le) hu (by positivity)

theorem high_price (hc : 0 < c) (hA : 51 + 2*|B| ≤ (A-4)*c)
    (hC : 1 ≤ C) (hr : 2*C ≤ r) (hn : 4 ≤ n) (hn' : n ≤ 2*r) (t : ℕ) :
    2 * (3^n * ((C*n)^(B*n) * M.thickness^(c*n - B*t))) ≤
      (r:ℝ)^(-50*(n:ℝ) + ((A+2)*|B|)*t) := by
  have hr₁ := M.scales.r_pos
  have hr₂ : (6:ℝ) ≤ r := by exact_mod_cast (by have := M.scales.order; omega : 6 ≤ r)
  have hn₁ : 1 ≤ n := by omega
  have hn₂ : (n:ℝ) ≤ 2*r := by exact_mod_cast hn'
  have ht : 2 * (3:ℝ)^n ≤ (r:ℝ)^(n:ℝ) := by
    rw [Real.rpow_natCast]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hr₂ _)
    rw [show (6:ℝ) = 2*3 by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
  have hf : C*n ≤ (r:ℝ)^(2:ℝ) := by
    rw [Real.rpow_two, sq]
    calc C * (n:ℝ) ≤ C * (2*r) := by gcongr
      _ = 2*C*r := by ring
      _ ≤ _ := by gcongr
  have hu : (C*n)^(B*n) ≤ (r:ℝ)^(2*(|B| * n)) := by
    rw [Real.rpow_mul (Nat.cast_nonneg _)]
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le hC (cast_one hn₁))
      (mul_le_mul_of_nonneg_right (le_abs_self B) (Nat.cast_nonneg n))).trans
        (Real.rpow_le_rpow (by positivity) hf (by positivity))
  have hw := M.thickness_pos
  rw [← mul_assoc, ← mul_assoc]
  refine exp_mul hr₁ (exp_mul hr₁ ht hu (by positivity) le_rfl)
    (M.thickness_exception hc n t) (by positivity) ?_
  linarith [mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α := ℝ) n)]

theorem top_price (hc : 0 < c) (hA : 410 ≤ A) (hC : 1 ≤ C) (hr : 3*C ≤ r) :
    C * M.thickness^(1/2+c) + C * M.thickness^(1/2+c) ≤ (r:ℝ)^(-200:ℝ) := by
  rw [← two_mul, ← mul_assoc]
  have hw := M.thickness_pos
  have h : 2*C ≤ (r:ℝ)^(1:ℝ) := by rw [Real.rpow_one]; linarith
  exact exp_mul M.scales.r_pos h (M.thickness_power (by positivity)) (by positivity)
    (by nlinarith [mul_nonneg (by linarith : 0 ≤ A-4) hc.le])

theorem third_price (hc : 0 < c) (hA : 58 ≤ (A-4)*c)
    (hr : 3*C ≤ r) {u : ℝ} (hu : u ≤ (r:ℝ)^(A+3)) (hu₀ : 0 ≤ u) :
    3 * (C * M.thickness^(1+c) * u) ≤ (r:ℝ)^(-50:ℝ) := by
  have hw := M.thickness_pos
  have h : 3*C ≤ (r:ℝ)^(1:ℝ) := by rwa [Real.rpow_one]
  rw [← mul_assoc, ← mul_assoc]
  exact exp_mul M.scales.r_pos (exp_mul M.scales.r_pos h
    (M.thickness_power (by positivity)) (by positivity) le_rfl) hu hu₀ (by linarith)

end Mesh

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
