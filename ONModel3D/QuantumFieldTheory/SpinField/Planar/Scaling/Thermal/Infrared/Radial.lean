module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Limit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The fixed-magnification lower estimate in Ir4 (6). The remainder
of the signed radial matrix element can have either sign and need not
be a discrete sum. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter MeasureTheory
open scoped Topology

/-- Radial expansion after removing the vacuum and separating the
first singlet of energy `e`. The other modes have a common gap. -/
def Radial (Q : FieldLaw 2) (H A : Dipole) (Δ e α x y D : ℝ) : Prop :=
  ∃ (μ : Measure ℝ) (f : ℝ → ℝ), Integrable f μ ∧ (∫ E, |f E| ∂μ) ≤ D ∧
    (∀ᵐ E ∂μ, e + 4 * α ≤ E) ∧
    ∀ k : ℕ, covariance Q (fun t => t^(-2*Δ)) H A 1 (2^k) =
      ((2 : ℝ)^k)^(-e) * (x*y) + ∫ E, ((2 : ℝ)^k)^(-E) * f E ∂μ

/-- Only the norm bound and the positive lower bounds for the two
couplings are required to be common across clusters. -/
def Coupled (P : FieldLaw 2) (G d : ℝ → ℝ) (H A : Dipole) (α : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ D : ℝ, ∀ (S : ℕ → ℝ) (Q : FieldLaw 2) (Δ e : ℝ),
    Limit P G d S Q Δ e → ∃ x y, c ≤ x ∧ c ≤ y ∧ Radial Q H A Δ e α x y D

variable {P Q : FieldLaw 2} {G d : ℝ → ℝ} {H A : Dipole} {S : ℕ → ℝ}
  {α Δ e x y D : ℝ}

/-- Multiplying by the leading energy leaves a summable power of the
scale ratio on the entire remainder. -/
theorem Radial.error (h : Radial Q H A Δ e α x y D) (k : ℕ) :
    |((2 : ℝ)^k)^e * covariance Q (fun t => t^(-2*Δ)) H A 1 (2^k) - x*y| ≤
      ((2 : ℝ)^k)^(-(4*α)) * D := by
  obtain ⟨μ, f, hi, hd, hs, he⟩ := h
  have hK : 0 < (2 : ℝ)^k := by positivity
  rw [he, mul_add, ← mul_assoc, ← Real.rpow_add hK, add_neg_cancel, Real.rpow_zero, one_mul,
    add_sub_cancel_left, ← integral_const_mul, ← Real.norm_eq_abs]
  have hb : ∀ᵐ E ∂μ, ‖((2 : ℝ)^k)^e * (((2 : ℝ)^k)^(-E) * f E)‖ ≤
      ((2 : ℝ)^k)^(-(4*α)) * |f E| := by
    filter_upwards [hs] with E hE
    rw [← mul_assoc, ← Real.rpow_add hK, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ one_le_two) (by linarith only [hE])) (abs_nonneg _)
  refine (norm_integral_le_of_norm_le (hi.abs.const_mul _) hb).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

/-- Choose the magnification first. The radius threshold may then
depend on it and on the current row. -/
theorem Coupled.eventually_pair (h : Coupled P G d H A α) (hα : 0 < α)
    (hG : ∀ s, 0 < s → 0 < G s) :
    ∃ a > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ (S : ℕ → ℝ) (Q : FieldLaw 2) (Δ e : ℝ),
      Limit P G d S Q Δ e → ∀ᶠ i in atTop, a ≤ pair d (covariance P G H A) (S i) k := by
  obtain ⟨c, hc, B, hb⟩ := h
  have ht := ((tendsto_rpow_neg_atTop (show 0 < 4*α by positivity)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))).mul_const B
  rw [zero_mul] at ht
  have hp := half_pos (mul_pos hc hc)
  refine ⟨_, hp, ?_⟩
  filter_upwards [ht.eventually_lt_const hp] with k hk S Q Δ e hl
  obtain ⟨u, v, hu, hv, hR⟩ := hb S Q Δ e hl
  refine ((hl.weighted hG H A k).eventually_const_lt ?_).mono fun _ h' => h'.le
  have hh := (abs_lt.mp ((hR.error k).trans_lt hk)).1
  linarith only [hh, mul_le_mul hu hv hc.le (hc.le.trans hu)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
