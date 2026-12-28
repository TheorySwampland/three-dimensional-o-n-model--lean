module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Residual
import Mathlib.Tactic.Linarith

/-! The speed bound is equivalent to a bound of exactly the same order
on the original lattice difference. Uniform comparison of units suffices
in both directions, including at the ordinary exponential rate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate

open Critical NonGaussian MeasureTheory Filter
open Speed (spacing error)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {H : ℝ → ℝ} {β ξ r C : ℝ}

theorem spacing_sq_le (hβ : β ≤ 1) :
    ∀ᶠ t in atTop, (spacing t).val ^ 2 ≤ error β t := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have he := Real.rpow_le_rpow_of_exponent_le ht hβ
  rw [Real.rpow_one] at he
  simp only [spacing, error, ← Real.exp_natCast_mul, Real.exp_le_exp, Nat.cast_ofNat]
  linarith

theorem bound_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) (hH : ∀ᶠ t in atTop, 0 ≤ H t) (hβ : β ≤ 1) :
    Speed.Bound H β (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, |residual ν (spacing t) p i| ≤ C * (H t + error β t) := by
  obtain ⟨L, U, D, hL, hU, hD, hc⟩ := comparison hν hS hp i
  have he := (spacing_sq_le hβ).and hH
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨U * C + D, by positivity, ?_⟩
    filter_upwards [h, he, hc] with t ht he' hc'
    rw [add_mul, mul_assoc U]
    exact hc'.2.trans (add_le_add (mul_le_mul_of_nonneg_left ht.2 hU.le)
      (mul_le_mul_of_nonneg_left (he'.1.trans (le_add_of_nonneg_left he'.2)) hD))
  · rintro ⟨C, hC, h⟩
    refine ⟨(C + D) / L, by positivity, ?_⟩
    filter_upwards [h, he, hc, eventually_hasDerivAt hν hS hp] with t ht he' hc' hd
    refine ⟨(hd i).differentiableAt, ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀' hL, add_mul]
    exact hc'.1.trans (add_le_add ht
      (mul_le_mul_of_nonneg_left (he'.1.trans (le_add_of_nonneg_left he'.2)) hD))

/-- The power allowed on the smoothing scale may vary with the observed
word. The mesh error has already been absorbed into the common rate. -/
theorem bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) (hH : ∀ᶠ t in atTop, 0 ≤ H t) (hβ : β ≤ 1) (hβξ : β < ξ) (hr : 0 < r)
    (hC : 0 ≤ C) (h : ∀ᶠ t in atTop, |residual ν (spacing t) p i| ≤ C * (H t + error ξ t ^ r)) :
    Speed.Bound H β (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) := by
  refine (bound_iff hν hS hp i hH hβ).mpr ⟨C, hC, ?_⟩
  filter_upwards [h, Speed.error_rpow_le hβξ hr] with t ht he
  exact ht.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate
