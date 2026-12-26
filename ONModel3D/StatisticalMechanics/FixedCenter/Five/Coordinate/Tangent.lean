module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Dissipation
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential.Regularity
import Mathlib.Tactic

/-! From a quadratic second-difference bound to the one-sided gradient
bound on the whole space. The argument passes to the tangent along a
sequence of shrinking dyadic chords. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate

open Filter Potential Linear
open scoped Topology

variable {ι : Type*} [Fintype ι]
local notation "E" => (ι → ℝ)

variable {f : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {B : ℝ}

private theorem dyadic_step
    (h : ∀ x v, f (x + v) + f (x - v) ≤ 2 * f x + B * (v ⬝ᵥ v))
    (x v : E) (r : ℝ) (hr : 0 < r) :
    r * (f (x + r⁻¹ • v) - f x) - B / 2 * (v ⬝ᵥ v) * r⁻¹ ≤
      r * 2 * (f (x + (r * 2)⁻¹ • v) - f x) - B / 2 * (v ⬝ᵥ v) * (r * 2)⁻¹ := by
  have h₁ := h (x + (r * 2)⁻¹ • v) ((r * 2)⁻¹ • v)
  have he : (r * 2)⁻¹ + (r * 2)⁻¹ = r⁻¹ := by field_simp; ring
  rw [add_assoc, ← add_smul, he, add_sub_cancel_right, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul] at h₁
  have h₂ : r * (B * ((r * 2)⁻¹ * ((r * 2)⁻¹ * (v ⬝ᵥ v)))) =
      B / 2 * (v ⬝ᵥ v) * r⁻¹ - B / 2 * (v ⬝ᵥ v) * (r * 2)⁻¹ := by
    field_simp
    ring
  linarith only [mul_le_mul_of_nonneg_left h₁ hr.le, h₂]

theorem tangent_upper (hf : ∀ x, HasFDerivAt f (dotProductCLM (g x)) x)
    (h : ∀ x v, f (x + v) + f (x - v) ≤ 2 * f x + B * (v ⬝ᵥ v)) (x v : E) :
    f (x + v) ≤ f x + (g x ⬝ᵥ v) + B / 2 * (v ⬝ᵥ v) := by
  let S (r : ℝ) := r * (f (x + r⁻¹ • v) - f x) - B / 2 * (v ⬝ᵥ v) * r⁻¹
  have hm (n : ℕ) : S 1 ≤ S (2 ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact ih.trans (dyadic_step h x v _ (by positivity))
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hnorm : Tendsto (fun n : ℕ => ‖(2 : ℝ) ^ n‖) atTop atTop := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using hp
  have hlim : Tendsto (fun n : ℕ => S (2 ^ n)) atTop (𝓝 (g x ⬝ᵥ v)) := by
    have h₁ := (hf x).lim v (c := fun n : ℕ => (2 : ℝ) ^ n) hnorm
    have h₂ := hp.inv_tendsto_atTop.const_mul (B / 2 * (v ⬝ᵥ v))
    simpa only [S, Pi.inv_apply, dotProductCLM_apply, smul_eq_mul, mul_zero, sub_zero]
      using h₁.sub h₂
  have hu := ge_of_tendsto' hlim hm
  simp only [S, inv_one, one_smul, mul_one, one_mul] at hu
  linarith

theorem upperField_of_tangent
    (h : ∀ x v, f (x + v) ≤ f x + (g x ⬝ᵥ v) + B / 2 * (v ⬝ᵥ v)) :
    UpperField g B := by
  intro x y
  have hx := h x (-(x - y))
  have hy := h y (x - y)
  rw [show x + -(x - y) = y by abel, dotProduct_neg, neg_dotProduct_neg] at hx
  rw [show y + (x - y) = x by abel] at hy
  rw [dotProduct_comm, sub_dotProduct]
  linarith

theorem envelope_lower_field {K : Set E} {U : E → E → ℝ} (h : Envelope K U B f g) :
    UpperField (-g) B := by
  apply upperField_of_tangent (f := -f)
  intro x v
  rw [Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, neg_dotProduct]
  linarith [h.lower x v]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate
