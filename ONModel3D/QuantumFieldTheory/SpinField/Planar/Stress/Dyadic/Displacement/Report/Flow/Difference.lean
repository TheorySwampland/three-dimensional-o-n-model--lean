module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Flow.Definition
public import Mathlib.Tactic.Positivity

/-!
# A dimension-free difference estimate by telescoping energy
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Flow

open MeasureTheory Gap.Report

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} {a b t u : ℝ}

namespace Evolution

variable (P : Evolution μ)

theorem drop (ht : 0 ≤ t) (hf : Test f a) :
    energy μ (f - P.act t f) + energy μ (P.act t f) ≤ energy μ f := by
  have ht' : 0 ≤ t/2 := by positivity
  have he : P.act t f = P.act (t/2) (P.act (t/2) f) := by
    simpa only [add_halves] using P.add ht' ht' hf
  have hh := P.contract ht' (P.test ht' hf)
  rw [← he] at hh
  have hi := P.symmetry ht' hf (P.test ht' hf)
  rw [← he] at hi
  have hc : energy μ (P.act t f) ≤ (∫ x, f x * P.act t f x ∂μ) := by
    rw [hi]
    simpa only [energy, sq] using hh
  rw [polarize hf (P.test ht hf)]
  linarith only [hc]

theorem telescoping (ht : 0 ≤ t) (hf : Test f a) (k : ℕ) :
    k * energy μ (P.act (k*t) (f-P.act t f)) + energy μ (P.act (k*t) f) ≤ energy μ f := by
  have hd := difference hf (P.test ht hf)
  induction k with
  | zero => simp only [Nat.cast_zero, zero_mul, zero_add, P.zero hf, le_refl]
  | succ k ih =>
    have hu : 0 ≤ (k:ℝ)*t := by positivity
    have h := P.drop ht (P.test hu hf)
    have hd' := P.contract ht (P.test hu hd)
    have he : P.act (k*t) (f-P.act t f) = P.act (k*t) f - P.act t (P.act (k*t) f) := by
      rw [P.sub hu hf (P.test ht hf), ← P.add ht hu hf, add_comm t, P.add hu ht hf]
    rw [← he] at h
    rw [Nat.cast_succ, show ((k:ℝ)+1)*t = t + (k:ℝ)*t by ring, P.add ht hu hd,
      P.add ht hu hf, add_mul, one_mul]
    have hk := mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg k)
    linarith only [hk, hd', h, ih]

theorem difference_bound (ht : 0 ≤ t) (hf : Test f a) {k : ℕ} (hk : 0 < k) :
    energy μ (P.act (k*t) (f-P.act t f)) ≤ (k : ℝ)⁻¹ * energy μ f := by
  rw [le_inv_mul_iff₀ (by positivity : 0 < (k:ℝ))]
  exact (le_add_of_nonneg_right (energy_nonneg _ _)).trans (P.telescoping ht hf k)

end Evolution

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Flow
end
