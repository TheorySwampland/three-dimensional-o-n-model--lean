module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Direction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A local comparison with high-order coefficients on both sides.
The original three observations are compared in the weighted inner
seminorm. The order m of the original variable can be chosen after k. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open PowerSeries

theorem positive_branch {k : ℕ} {a : ℝ} {U : Direction}
    (hs : 0 ≤ coeff 0 U) (h₀ : testNorm k a (1-U*U) ≤ 1/4)
    (h₁ : testNorm k a (U - C (coeff 0 U)) ≤ 1/16) :
    testNorm k a (1-U) ≤ 1/2 := by
  have h := (test_constant k a _).trans h₀
  rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_mul, map_one,
    ← coeff_zero_eq_constantCoeff_apply] at h
  have h₂ : |1 - coeff 0 U| ≤ 1/4 := by
    rw [show 1 - coeff 0 U * coeff 0 U = (1 - coeff 0 U)*(coeff 0 U + 1) by ring, abs_mul] at h
    exact (le_mul_of_one_le_right (abs_nonneg _)
      ((le_add_of_nonneg_left hs).trans (le_abs_self _))).trans h
  have h₃ : testNorm k a (1-C (coeff 0 U)) ≤ 1/4 := by
    rw [← map_one (C (R := ℝ)), ← map_sub, testNorm, radius_C, realNorm_eq]
    exact h₂
  rw [show 1-U = (1-C (coeff 0 U)) - (U-C (coeff 0 U)) by ring]
  exact (map_sub_le_add _ _ _).trans ((add_le_add h₃ h₁).trans (by norm_num))

/-- The d and D entries are relative to the same original marginal,
and u and U are roots in the same original reference units. -/
structure Pair where
  d : Shift
  u : Shift
  f : Shift
  D : Direction
  U : Direction
  F : Direction
  marginal : coeff 0 d = 1
  reference : coeff 0 u = 1
  branch : 0 ≤ coeff 0 U

namespace Pair

variable (v : Pair) {k m : ℕ} {a r δ : ℝ}

def discrepancy (k m : ℕ) (a : ℝ) : ℝ :=
  testNorm k a (v.D - read m v.d) + testNorm k a (v.U*v.U - read m (v.u*v.u)) +
    testNorm k a (v.D*v.U*v.F - read m (v.d*v.u*v.f))

theorem discrepancy_nonneg (k m : ℕ) (a : ℝ) : 0 ≤ v.discrepancy k m a :=
  add_nonneg (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) (apply_nonneg _ _)

/-- Single-leg moment controls at the original and the shifted points.
The target bound never takes a moment of a likelihood ratio. -/
def original (k m : ℕ) (a r : ℝ) : ℝ :=
  16 * (radius (testNorm k a) m (r^2) v.d + radius (testNorm k a) m (r^2) v.u +
    radius (testNorm k a) m (r^2) v.f)

def shifted (k : ℕ) : ℝ := 16 * testNorm k 1 v.U + testNorm k 1 v.F

theorem original_nonneg (k m : ℕ) (a r : ℝ) : 0 ≤ v.original k m a r :=
  mul_nonneg (by norm_num) (add_nonneg (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
    (apply_nonneg _ _))

theorem shifted_nonneg (k : ℕ) : 0 ≤ v.shifted k :=
  add_nonneg (mul_nonneg (by norm_num) (apply_nonneg _ _)) (apply_nonneg _ _)

theorem source_bound (k m : ℕ) (a r : ℝ) :
    radius (testNorm k a) m (r^2) v.f ≤ v.original k m a r := by
  unfold original
  linarith only [apply_nonneg (radius (testNorm k a) m (r^2)) v.f,
    apply_nonneg (radius (testNorm k a) m (r^2)) v.d,
    apply_nonneg (radius (testNorm k a) m (r^2)) v.u]

theorem target_bound (k : ℕ) : testNorm k 1 v.F ≤ v.shifted k :=
  le_add_of_nonneg_left (mul_nonneg (by norm_num) (apply_nonneg _ _))

theorem compare (ha : 0 ≤ a) (hu : a ≤ 1) (hr : 1 ≤ r) (har : a*r ≤ 1)
    (hδ : (r⁻¹)^(m+1) ≤ δ) (hδ' : δ ≤ 1/16)
    (hA : v.original k m a r ≤ r) (hB : v.shifted k ≤ r)
    (he : v.discrepancy k m a ≤ δ) :
    testNorm k a (v.F - read m v.f) ≤ 84 * δ * r := by
  unfold original at hA
  have hd := apply_nonneg (radius (testNorm k a) m (r^2)) v.d
  have h₀ := apply_nonneg (radius (testNorm k a) m (r^2)) v.u
  have hf := apply_nonneg (radius (testNorm k a) m (r^2)) v.f
  obtain ⟨hd₁, hd₂, _⟩ := unit_bounds (test_one k a) hr v.marginal
    (by linarith only [hA, hd, h₀, hf] :
      radius (testNorm k a) m (r^2) v.d ≤ r/16)
  obtain ⟨hu₁, hu₂, hu₃⟩ := unit_bounds (test_one k a) hr v.reference
    (by linarith only [hA, hd, h₀, hf] :
      radius (testNorm k a) m (r^2) v.u ≤ r/16)
  have hf' : radius (testNorm k a) m r v.f ≤ r := by
    refine le_trans ?_ ((v.source_bound k m a r).trans hA)
    rw [radius_eq, radius_eq, abs_of_nonneg (zero_le_one.trans hr), abs_of_nonneg (sq_nonneg r)]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hr) (le_self_pow₀ hr (by decide : (2:ℕ) ≠ 0)) i)
      (apply_nonneg _ _)
  unfold discrepancy at he
  have hn₁ := apply_nonneg (testNorm k a) (v.D - read m v.d)
  have hn₂ := apply_nonneg (testNorm k a) (v.U*v.U - read m (v.u*v.u))
  have hn₃ := apply_nonneg (testNorm k a) (v.D*v.U*v.F - read m (v.d*v.u*v.f))
  have hD : testNorm k a (1-v.D) ≤ 1/2 := by
    rw [show 1-v.D = (1-read m v.d) - (v.D-read m v.d) by ring]
    refine (map_sub_le_add _ _ _).trans ?_
    linarith only [hn₂, hn₃, he, hδ', hd₂]
  have hU : testNorm k a (1-v.U) ≤ 1/2 := by
    refine positive_branch v.branch ?_ ((test_positive ha hu _ _).trans ?_)
    · rw [show 1-v.U*v.U = (1-read m (v.u*v.u)) - (v.U*v.U-read m (v.u*v.u)) by ring]
      refine (map_sub_le_add _ _ _).trans ?_
      linarith only [hn₁, hn₃, he, hδ', hu₃]
    · unfold shifted at hB
      have h₁ : 16 * testNorm k 1 v.U ≤ r :=
        (le_add_of_nonneg_right (apply_nonneg _ _)).trans hB
      linarith only [(mul_le_mul_of_nonneg_left h₁ ha).trans har]
  exact conditional_error (test_one k a).le (test_double k a) hr hδ hr hd₁ hu₁ hf'
    hD hU (hu₂.trans (by norm_num)) (by linarith only [hn₂, hn₃, he])
      (by linarith only [hn₁, hn₃, he]) (by linarith only [hn₁, hn₂, he])

end Pair
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
