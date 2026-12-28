module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Bond
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semifield

/-! Conversion from the scaling dimension of a thermal insertion to the
temperature exponent. The radius is rounded before evaluating the bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit

open Filter MeasureTheory
open NonGaussian (betaChi)
open scoped Topology

/-- Fixed multipliers on one realizing sequence, as in temperature/unit.md
(1). The exponent is allowed to depend on the magnetic cluster law. -/
def Scale (ν : ProbabilityMeasure (SpinConfiguration 2)) (u : ℕ → ℕ) (e : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a →
    Tendsto (fun i => p ν ⌊a * (u i : ℝ)⌋₊ / p ν (u i)) atTop (𝓝 (a ^ (-e)))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : ℕ → ℕ} {e : ℝ}

/-- It suffices to read the separated pair of actual heat bonds. -/
theorem scale_of_heatCov (hν : IsFreeBoundaryState betaChi ν)
    (h : ∀ a : ℝ, 0 < a →
      Tendsto (fun i => heatCov ν ⌊a * (u i : ℝ)⌋₊ / heatCov ν (u i))
        atTop (𝓝 (a ^ (-2 * e)))) : Scale ν u e := by
  intro a ha
  have ht := (h a ha).sqrt
  rw [show -2 * e = -e * (↑(2:ℕ) : ℝ) by push_cast; ring, Real.rpow_mul_natCast ha.le,
    Real.sqrt_sq (Real.rpow_pos_of_pos ha _).le] at ht
  exact ht.congr fun _ => Real.sqrt_div (heatCov_nonneg hν _) _

/-- The cubic factor uses the original lattice spacing. -/
theorem Scale.temperature (hs : Scale ν u e) (hu : Tendsto u atTop atTop)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => T ν ⌊a * (u i : ℝ)⌋₊ / T ν (u i)) atTop (𝓝 (a ^ (3 - e))) := by
  have ht := (tendsto_nat_floor_mul_div_atTop ha.le).comp
    (tendsto_natCast_atTop_atTop.comp hu)
  have h := (ht.pow 3).mul (hs a ha)
  rw [show 3 - e = (↑(3:ℕ) : ℝ) + -e by push_cast; ring, Real.rpow_add ha, Real.rpow_natCast]
  refine h.congr fun i => ?_
  simp only [Function.comp_apply, T, div_pow, div_mul_div_comm]

/-- Inverting the scale uses precisely the integer quotient required by
the fixed-dose amplification argument. -/
theorem ratio (hu : Tendsto u atTop atTop) (hs : Scale ν u e) : Ratio (T ν) u (3 - e) := by
  intro a ha
  have hp : 0 < (a : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans ha)
  have h := (hs.temperature hu (inv_pos.mpr hp)).inv₀
    (Real.rpow_pos_of_pos (inv_pos.mpr hp) _).ne'
  rw [Real.inv_rpow hp.le, inv_inv] at h
  simpa only [inv_div, inv_mul_eq_div, Nat.floor_div_eq_div] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit
end
