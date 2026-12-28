module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Polynomial.Pair
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Positivity

/-! # Dyadic moment bookkeeping for fair magnetic answers -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Signs

abbrev Draw := Tag → Relay.Bit

/-- A dyadic moment of a nonnegative test under the product sign law. -/
structure Power (r : ℕ) (f : Draw → ℝ) (a : ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ y, 0 ≤ f y
  pos : 0 ≤ a
  bound : (∫⁻ y, ENNReal.ofReal (f y) ^ (2 ^ r) ∂bits) ≤ ENNReal.ofReal a ^ (2 ^ r)

namespace Power

variable {r : ℕ} {f g : Draw → ℝ} {a b c : ℝ}

theorem const (r : ℕ) (ha : 0 ≤ a) : Power r (fun _ => a) a :=
  ⟨measurable_const,fun _ => ha,ha,by simp⟩

theorem mono (hf : Power r f a) (h : a ≤ b) : Power r f b :=
  ⟨hf.meas,hf.nonneg,hf.pos.trans h,
    hf.bound.trans (pow_le_pow_left₀ (by simp) (ENNReal.ofReal_le_ofReal h) _)⟩

theorem scale (hf : Power r f a) (hc : 0 ≤ c) : Power r (fun y => c * f y) (c * a) := by
  refine ⟨measurable_const.mul hf.meas,fun _ => mul_nonneg hc (hf.nonneg _),
    mul_nonneg hc hf.pos,?_⟩
  simp only [ENNReal.ofReal_mul hc,mul_pow]
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact mul_le_mul_right hf.bound _

theorem add (hf : Power r f a) (hg : Power r g b) :
    Power r (fun y => f y + g y) (a + b) := by
  refine ⟨hf.meas.add hg.meas,fun _ => add_nonneg (hf.nonneg _) (hg.nonneg _),
    add_nonneg hf.pos hg.pos,?_⟩
  have hn : 1 ≤ (2 : ℕ) ^ r := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hz : (2 : ℕ) ^ r ≠ 0 := by positivity
  have h := ENNReal.lintegral_Lp_add_le (μ := bits) hf.meas.ennreal_ofReal.aemeasurable
    hg.meas.ennreal_ofReal.aemeasurable (show 1 ≤ (((2 : ℕ) ^ r : ℕ) : ℝ) by exact_mod_cast hn)
  simp only [Pi.add_apply,ENNReal.rpow_natCast,one_div] at h
  have ht := h.trans (add_le_add (ENNReal.rpow_le_rpow hf.bound (by positivity))
    (ENNReal.rpow_le_rpow hg.bound (by positivity)))
  rw [ENNReal.pow_rpow_inv_natCast hz,ENNReal.pow_rpow_inv_natCast hz] at ht
  have h' := pow_le_pow_left₀ (by simp) ht ((2 : ℕ) ^ r)
  rw [ENNReal.rpow_inv_natCast_pow hz] at h'
  simp only [ENNReal.ofReal_add (hf.nonneg _) (hg.nonneg _), ENNReal.ofReal_add hf.pos hg.pos]
  exact h'

end Power

end Signs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
