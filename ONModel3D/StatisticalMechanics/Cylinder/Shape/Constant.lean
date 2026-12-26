module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Screen
import Mathlib.Tactic

/-! The constant oscillator contributes a logarithmic singularity. Its remainder is at most twice the scaled mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}

theorem log_sandwich {x : ℝ} (hx : 0 < x) :
    Real.log x - x ≤ Real.log (1 - Real.exp (-x)) ∧
      Real.log (1 - Real.exp (-x)) ≤ Real.log x := by
  have hp : 0 < 1 - Real.exp (-x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have he : x * Real.exp (-x) ≤ 1 - Real.exp (-x) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith only [h]
  have hl := Real.log_le_log (mul_pos hx (Real.exp_pos _)) he
  rw [Real.log_mul hx.ne' (Real.exp_ne_zero _), Real.log_exp] at hl
  exact ⟨by linarith only [hl], Real.log_le_log hp (by linarith only [Real.add_one_le_exp (-x)])⟩

theorem constant_limit (hr : 0 < r) :
    Tendsto (fun t : ℝ => Real.log (1 - Real.exp (-(r : ℝ) * √t)) -
      (Real.log r + Real.log t / 2)) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := hi.sqrt.const_mul (-(r : ℝ))
  rw [Real.sqrt_zero, mul_zero] at ht
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, -(r : ℝ) * √t ≤ Real.log (1 - Real.exp (-(r : ℝ) * √t)) -
      (Real.log r + Real.log t / 2) ∧
      Real.log (1 - Real.exp (-(r : ℝ) * √t)) - (Real.log r + Real.log t / 2) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t h
    have hp : 0 < t := h
    have hl := log_sandwich (mul_pos (Nat.cast_pos.mpr hr) (Real.sqrt_pos.mpr hp))
    rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt hp.le] at hl
    rw [neg_mul]
    constructor <;> linarith only [hl.1, hl.2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
