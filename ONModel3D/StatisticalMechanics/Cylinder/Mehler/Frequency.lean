module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Covariance
public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Result
import Mathlib.Tactic

/-! The half-period correlation and the opposite Fourier label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter Restriction Rotor
open scoped ComplexConjugate
open scoped Topology Matrix NNReal Real

variable {N L : ℕ+} {r R : ℕ} {k : Mode} {τ : Momentum → ℂ}

def opposite (k : Mode) : Mode := ⟨-k.val, neg_ne_zero.mpr k.property⟩

theorem opposite_val (k : Mode) : (opposite k).val = -k.val := rfl

theorem opposite_opposite (k : Mode) : opposite (opposite k) = k := Subtype.ext (neg_neg k.val)

theorem omega_opposite (k : Mode) : Shape.omega (opposite k) = Shape.omega k := by
  simp [Shape.omega, Energy.length, opposite]

theorem omega_pos (k : Mode) : 0 < Shape.omega k :=
  mul_pos (by positivity) (zero_lt_one.trans_le (Energy.length_ge k))

def half (r : ℕ) (k : Mode) : ℝ := Real.exp (-((r : ℝ) * Shape.omega k / 2))

theorem half_mem (hr : 0 < r) (k : Mode) : half r k ∈ Set.Ioo (0 : ℝ) 1 := by
  have hk := omega_pos k
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity))⟩

theorem half_sq (r : ℕ) (k : Mode) :
    half r k ^ 2 = Real.exp (-(r : ℝ) * Shape.omega k) := by
  rw [half, sq, ← Real.exp_add]
  congr 1
  ring

theorem half_opposite (r : ℕ) (k : Mode) : half r (opposite k) = half r k := by
  rw [half, half, omega_opposite]

theorem phase_opposite (h₀ : τ 0 = 1) (ha : ∀ x y, τ (x + y) = τ x * τ y)
    (hn : ∀ x, ‖τ x‖ = 1) (k : Mode) :
    τ (opposite k).val = conj (τ k.val) := by
  apply mul_left_cancel₀ (show τ k.val ≠ 0 from norm_ne_zero_iff.mp ((hn _).trans_ne one_ne_zero))
  rw [← ha, opposite_val, add_neg_cancel, h₀, Complex.mul_conj', hn, Complex.ofReal_one, one_pow]

theorem fugacity (r : ℕ) (τ : Momentum → ℂ) (k : Mode) :
    Fock.fugacity r τ k = (half r k ^ 2 : ℝ) * τ k.val := by
  rw [half_sq]
  rfl

theorem variance_half (r : ℕ) (k : Mode) :
    variance (half r k) (half r k) = Real.cosh ((r : ℝ) * Shape.omega k / 2) /
      Real.sinh ((r : ℝ) * Shape.omega k / 2) := by
  let x := (r : ℝ) * Shape.omega k / 2
  change variance (Real.exp (-x)) (Real.exp (-x)) = Real.cosh x / Real.sinh x
  rw [variance, Real.cosh_eq, Real.sinh_eq, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),
    ← mul_div_mul_left (Real.exp x + Real.exp (-x)) _ (Real.exp_pos (-x)).ne', mul_add, mul_sub,
    ← Real.exp_add (-x) x, neg_add_cancel, Real.exp_zero]

theorem cross_half (r : ℕ) (k : Mode) :
    cross (half r k) (half r k) = (Real.sinh ((r : ℝ) * Shape.omega k / 2))⁻¹ := by
  let x := (r : ℝ) * Shape.omega k / 2
  change cross (Real.exp (-x)) (Real.exp (-x)) = (Real.sinh x)⁻¹
  rw [cross, Real.sinh_eq, inv_div,
    ← mul_div_mul_left 2 _ (Real.exp_pos (-x)).ne', mul_sub,
    ← Real.exp_add (-x) x, neg_add_cancel, Real.exp_zero, mul_two]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler
end
