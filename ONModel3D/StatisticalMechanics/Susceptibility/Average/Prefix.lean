module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Motion

/-! The reverse-prefix bound at finite length. In place of comparing products of
local pairing denominators one by one, integrate the extra leg at the enlarged
radius and use the fixed-sector dilation estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open Sector
open Transfer

namespace Rotor

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)
  {q : V → ℝ} {L : ℝ}

omit [Fintype V] in
theorem offset_nonneg (x : V) : 0 ≤ (Pi.single x 2 : V → ℝ) := by
  intro y
  by_cases h : y = x <;> simp [h]

/-- Integrate the new endpoint over a full unit interval above the original
table. It pays for every endpoint radius in the tagged integral. -/
theorem raw_le_hold (x : V) (k : ℕ) (hq : 0 ≤ q) :
    R.raw x k q ≤ hold x (R.sealed x k) (q + Pi.single x 2) := by
  let Q := q + Pi.single x 2
  let F (t : ℝ) := R.sealed x k (Function.update Q x t)
  have hQ : Q x = q x + 2 := by simp [Q]
  have hp : q x + 1 ≤ Q x := by rw [hQ]; linarith
  have hc : Continuous F := (R.sealed x k).continuous.comp (continuous_section _ _)
  have hn : 0 ≤ q x := hq x
  have ha : 0 ≤ q x + 1 := by positivity
  have h1 : (∫ t in q x + 1..Q x, R.raw x k q) = R.raw x k q := by
    rw [intervalIntegral.integral_const, hQ, smul_eq_mul]
    ring
  refine h1.symm.trans_le (le_trans ?_ (intervalIntegral.integral_mono_interval ha hp le_rfl
    (ae_of_all _ fun t => R.sealed_nonneg x k (Function.update Q x t))
    (hc.intervalIntegrable _ _)))
  refine intervalIntegral.integral_mono_on hp (continuous_const.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) ?_
  intro t ht
  have hl : q ≤ Function.update Q x t := by
    intro y
    by_cases h : y = x
    · rw [h, Function.update_self]
      exact (le_add_of_nonneg_right one_pos.le).trans ht.1
    rw [Function.update_of_ne h]
    exact le_add_of_nonneg_right (offset_nonneg x y)
  refine (R.raw_mono x k hl).trans ?_
  rw [sealed_eq, Function.update_self]
  exact le_mul_of_one_le_left (R.raw_nonneg _ _ _)
    (one_le_pow₀ (Real.one_le_sqrt.mpr ((le_add_of_nonneg_left hn).trans ht.1)))

theorem sealed_offset (x : V) (k : ℕ) (h : R.Limited L) (hL : 0 ≤ L) :
    R.sealed x (k+1) (1 + Pi.single x 2) ≤
      Real.exp (2 * Degree.allowance L k) * R.sealed x (k+1) 1 := by
  have he : (1:V → ℝ) + Pi.single x 2 = Function.update (1 : V → ℝ) x 3 := by
    funext y
    by_cases h : y = x <;> norm_num [h]
  rw [he]
  simp only [sealed, ContinuousMap.coe_mk, extend_update, extend_one]
  exact Degree.enlarge R.graph (o := none) (by simp) (R.jump_limit h x) hL k

/-- Disorder/charge.md (8), for every finite number of jumps and nonnegative
field strengths, including zero. -/
theorem reverse_bound (h : R.Limited L) (hL : 0 ≤ L) (n : ℕ) (x : V) (k : ℕ) :
    out R.f (paths R.base n (put x (R.raw x k))) 1 ≤
      2 * Real.exp (2 * Degree.allowance L k) * (R.Z 1 * R.moment x (k+1)) := by
  refine (reverse_le R.base n R.f R.field x zero_le_one (offset_nonneg x)
    (fun r _ => R.sealed_nonneg x k r) (fun _ hr _ => R.raw_le_hold x k hr)).trans ?_
  refine (R.paths_moving x k n (add_nonneg zero_le_one (offset_nonneg x))).trans ?_
  rw [mul_assoc 2, ← sealed_one]
  exact mul_le_mul_of_nonneg_left (R.sealed_offset x k h hL) zero_le_two

end Rotor

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
