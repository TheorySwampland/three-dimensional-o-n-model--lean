module

public import ONModel3D.StatisticalMechanics.Cylinder.AngularLimit.Bound
public import ONModel3D.StatisticalMechanics.Cylinder.AngularLimit.Mode
import Mathlib.Tactic

/-! Taking the square root of the missing angular mass halves the decay rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit

open Direction MeasureTheory Filter
open Cylinder.Frame (normal)
open scoped Topology ENNReal InnerProductSpace

variable {N L : ℕ+} {β ρ μ ε : ℝ} {R : ℕ}

open Real

theorem allowance_le (N : ℕ+) (hR : 0 < R) :
    allowance N R ^ 2 ≤ Shape.d N * Shape.B R := by
  rw [allowance_sq N hR, floor]
  linarith [Real.add_one_le_exp (-Shape.d N * Shape.B R / 2)]

theorem decay (N : ℕ+) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 0 < R →
    2 * allowance N R ≤ C * Real.exp (-Real.pi * R) := by
  obtain ⟨A, hA, hB⟩ := B_decay
  have hd := Shape.d_nonneg N
  refine ⟨2 * Real.sqrt (Shape.d N * A) + 1, by positivity, ?_⟩
  intro R hR
  have h : allowance N R ≤ Real.sqrt (Shape.d N * A) * Real.exp (-π * R) := by
    apply (sq_le_sq₀ (allowance_nonneg _ _) (by positivity)).mp
    refine (allowance_le N hR).trans
      ((mul_le_mul_of_nonneg_left (hB R hR) hd).trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hd hA.le), sq (Real.exp _),
      ← Real.exp_add, show -π * R + -π * R = -(2 * π) * R by ring, mul_assoc]
  linarith [Real.exp_pos (-π * R)]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit
end
