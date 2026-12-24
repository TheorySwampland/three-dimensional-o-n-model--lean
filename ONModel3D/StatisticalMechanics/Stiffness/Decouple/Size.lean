module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bounds for the norm of a real function in one Lebesgue space. They add over
finite sums, and an integer order is the same as a bound for an absolute moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open MeasureTheory
open scoped ENNReal

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} {f g : X → ℝ} {a b : ℝ}

/-- The norm of f of order p is at most b. -/
structure Sized (μ : Measure X) (p : ℝ≥0∞) (f : X → ℝ) (b : ℝ) : Prop where
  measurable : AEStronglyMeasurable f μ
  nonneg : 0 ≤ b
  bound : eLpNorm f p μ ≤ ENNReal.ofReal b

namespace Sized

theorem mono (h : Sized μ p f a) (hab : a ≤ b) : Sized μ p f b :=
  ⟨h.measurable, h.nonneg.trans hab, h.bound.trans (ENNReal.ofReal_le_ofReal hab)⟩

theorem add (hp : 1 ≤ p) (hf : Sized μ p f a) (hg : Sized μ p g b) :
    Sized μ p (fun x => f x + g x) (a + b) where
  measurable := hf.measurable.add hg.measurable
  nonneg := add_nonneg hf.nonneg hg.nonneg
  bound := (eLpNorm_add_le hp).trans
    ((add_le_add hf.bound hg.bound).trans_eq (ENNReal.ofReal_add hf.nonneg hg.nonneg).symm)

theorem const_mul (hf : Sized μ p f a) (c : ℝ) : Sized μ p (fun x => c * f x) (|c| * a) where
  measurable := hf.measurable.const_mul c
  nonneg := mul_nonneg (abs_nonneg _) hf.nonneg
  bound := by
    have h := eLpNorm_const_smul c f p μ
    refine (le_of_eq h).trans ?_
    rw [ENNReal.ofReal_mul (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
    exact mul_le_mul_right hf.bound _

theorem sum (hp : 1 ≤ p) (s : Finset ι) {f : ι → X → ℝ} {b : ι → ℝ}
    (h : ∀ i ∈ s, Sized μ p (f i) (b i)) : Sized μ p (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using aestronglyMeasurable_const, by simp, by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hp
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem of_abs_le (hg : Sized μ p g b) (hf : AEStronglyMeasurable f μ)
    (h : ∀ x, |f x| ≤ g x) : Sized μ p f b :=
  ⟨hf, hg.nonneg, (eLpNorm_mono_ae_real hf (.of_forall h)).trans hg.bound⟩

/-- The bound depends on the absolute value only. -/
theorem of_abs_le' (hf : Sized μ p f b) (h : AEStronglyMeasurable f μ) :
    Sized μ p (fun x => |f x|) b :=
  ⟨h.norm, hf.nonneg, (eLpNorm_mono_ae h.norm (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs])).trans hf.bound⟩

end Sized

theorem lintegral_abs_pow (f : X → ℝ) (m : ℕ) :
    ∫⁻ x, ‖f x‖ₑ ^ (m:ℝ) ∂μ = ∫⁻ x, ENNReal.ofReal (|f x| ^ m) ∂μ :=
  lintegral_congr fun x => by
    rw [ENNReal.rpow_natCast, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_pow (abs_nonneg _)]

/-- A bound for an absolute moment is a bound for a norm. -/
theorem sized_of_moment {m : ℕ} (hm : 1 ≤ m) (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun x => |f x| ^ m) μ) (hb : 0 ≤ b) (h : ∫ x, |f x| ^ m ∂μ ≤ b ^ m) :
    Sized μ m f b := by
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm)
  refine ⟨hf, hb, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast Nat.one_le_iff_ne_zero.mp hm)
    (ENNReal.natCast_ne_top m) hf, ENNReal.toReal_natCast, lintegral_abs_pow,
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => pow_nonneg (abs_nonneg _) m)]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_pow hb, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hm0,
    ENNReal.rpow_one]

/-- A bound for a norm is a bound for an absolute moment. -/
theorem Sized.moment {m : ℕ} (hm : 1 ≤ m) (h : Sized μ m f b) :
    Integrable (fun x => |f x| ^ m) μ ∧ ∫ x, |f x| ^ m ∂μ ≤ b ^ m := by
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm)
  have h1 := h.bound
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast Nat.one_le_iff_ne_zero.mp hm)
    (ENNReal.natCast_ne_top m) h.measurable, ENNReal.toReal_natCast, lintegral_abs_pow] at h1
  have h2 := ENNReal.rpow_le_rpow h1 (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hm0, ENNReal.rpow_one, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow h.nonneg] at h2
  have h0 : ∀ x, 0 ≤ |f x| ^ m := fun x => pow_nonneg (abs_nonneg _) m
  have hf : AEStronglyMeasurable (fun x => |f x| ^ m) μ := h.measurable.norm.pow m
  refine ⟨⟨hf, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (.of_forall h0)]
    exact h2.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hf]
    exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg h.nonneg m) h2

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
