module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Spectral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform effects of rounding the pair separation and moving the
magnetic point on a true sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

open Real Filter Finset

open MeasureTheory Marker

variable {x β Δ r σ K : ℝ}

private theorem cubic (hl : 1/2 ≤ x) (hu : x ≤ 2) :
    |(x^3)⁻¹ - 1| ≤ 64 * |x - 1| := by
  have hp : 0 < x := by linarith only [hl]
  have h₁ : x^2 + x + 1 ≤ 8 := by
    linarith only [hu, pow_le_pow_left₀ hp.le hu 2]
  have h₂ : (x^2+x+1) / x^3 ≤ 64 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h₁, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hl 3]
  rw [show (x^3)⁻¹ - 1 = (x^2+x+1)/x^3 * (1-x) by field_simp; ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (x^2+x+1)/x^3), abs_sub_comm 1]
  exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)

/-- A dimension-independent kernel bound for the magnetic range
0 ≤ 2Δ ≤ 3. It applies also to a pair whose separation was rounded. -/
theorem kernel (hb : 0 ≤ β) (hβ : β ≤ 3) (hx : |x-1| ≤ 1/2) :
    |x ^ (-β) - 1| ≤ 64 * |x-1| := by
  have hl : 1/2 ≤ x := by linarith only [(abs_le.mp hx).1]
  have hu : x ≤ 2 := by linarith only [(abs_le.mp hx).2]
  have hp : 0 < x := by linarith only [hl]
  have ht : x ^ (-(3:ℝ)) = (x^3)⁻¹ := by
    rw [Real.rpow_neg hp.le, Real.rpow_ofNat]
  apply le_trans _ (cubic hl hu)
  rcases le_total x 1 with h | h
  · have h₀ : 1 ≤ x ^ (-β) := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_ge hp h (neg_nonpos.mpr hb)
    have h₁ := Real.rpow_le_rpow_of_exponent_ge hp h (neg_le_neg hβ)
    rw [ht] at h₁
    rw [abs_of_nonneg (sub_nonneg.mpr h₀), abs_of_nonneg (sub_nonneg.mpr (h₀.trans h₁))]
    exact sub_le_sub h₁ le_rfl
  · have h₀ : x ^ (-β) ≤ 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le h (neg_nonpos.mpr hb)
    have h₁ := Real.rpow_le_rpow_of_exponent_le h (neg_le_neg hβ)
    rw [ht] at h₁
    rw [abs_of_nonpos (sub_nonpos.mpr h₀), abs_of_nonpos (sub_nonpos.mpr (h₁.trans h₀))]
    exact neg_le_neg (sub_le_sub h₁ le_rfl)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : Ω → ℝ}

/-- Inversion kernel on one sphere. The central and displaced
representatives are measured in the same leg unit. -/
structure Motion (μ : Measure Ω) (p q : Ω → ℝ) (v Δ : ℝ) : Prop where
  origin : MemLp p 2 μ
  moved : MemLp q 2 μ
  cross : (∫ x, p x * q x ∂μ) = ∫ x, p x ^ 2 ∂μ
  square : (∫ x, q x ^ 2 ∂μ) = (∫ x, p x ^ 2 ∂μ) * (1-v^2) ^ (-(2*Δ))

theorem Motion.error {v : ℝ} (h : Motion μ p q v Δ)
    (hΔ : 0 ≤ 2*Δ) (hβ : 2*Δ ≤ 3) (hv : |v| ≤ 1/2) (hp : Second μ p K) :
    Second μ (p-q) (8*K*|v|) := by
  have hu : |1-v^2-1| = v^2 := by rw [sub_right_comm, sub_self, zero_sub, abs_neg,
    abs_of_nonneg (sq_nonneg _)]
  have h₀ : |1-v^2-1| ≤ 1/2 := by
    rw [hu]
    linarith only [sq_abs v, pow_le_pow_left₀ (abs_nonneg _) hv 2]
  have hc := (le_abs_self _).trans (kernel hΔ hβ h₀)
  rw [hu] at hc
  have hx : 0 ≤ ∫ x, p x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  refine ⟨h.origin.sub h.moved, ?_⟩
  rw [← square_eq (h.origin.sub h.moved), MemLp.toLp_sub h.origin h.moved,
    norm_sub_sq_real, square_eq, square_eq, inner_eq, h.cross, h.square, mul_pow, sq_abs]
  linarith only [mul_le_mul_of_nonneg_left hc hx,
    mul_le_mul_of_nonneg_right hp.2 (sq_nonneg v)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration
