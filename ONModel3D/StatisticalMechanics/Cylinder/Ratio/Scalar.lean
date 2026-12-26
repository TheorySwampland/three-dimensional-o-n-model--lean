module

public import ONModel3D.StatisticalMechanics.Cylinder.Ratio.Definition
import Mathlib.Tactic

/-! The second moment of one centered normal density relative to another depends only on the variance ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter Mehler Restriction Rotor
open scoped ComplexConjugate
open scoped Topology Matrix NNReal Real

variable {s t u v : ℝ}

def relative (s x : ℝ) : ℝ := phi s 0 x / phi 1 0 x

def cost (t : ℝ) : ℝ := (√(t * (2 - t)))⁻¹

theorem cost_pos (ht : t ∈ Set.Ioo (0 : ℝ) 2) : 0 < cost t :=
  inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2)))

theorem amp_pos (hs : 0 < s) : 0 < amp s :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem amp_sq (hs : 0 < s) : amp s ^ 2 = (2 * Real.pi * s)⁻¹ := by
  rw [amp, inv_pow, Real.sq_sqrt (by positivity)]

theorem constants (hs : 0 < s) (ht : 0 < t) (h : s / t < 2) :
    amp s ^ 2 / amp t = cost (s / t) * amp (s / (2 - s / t)) := by
  have hr := sub_pos.mpr h
  have hx := div_pos hs ht
  have hc := div_pos hs hr
  apply (sq_eq_sq₀ (div_nonneg (sq_nonneg _) (amp_pos ht).le)
    (mul_nonneg (cost_pos ⟨hx, h⟩).le (amp_pos hc).le)).mp
  rw [div_pow, mul_pow, amp_sq hs, amp_sq ht, amp_sq hc, cost, inv_pow, inv_pow,
    Real.sq_sqrt (mul_pos hx hr).le]
  generalize hw : 2 - s / t = w
  rw [hw] at hr
  field_simp

theorem scalar_density (hs : 0 < s) (ht : 0 < t) (h : s / t < 2) (x : ℝ) :
    phi s 0 x ^ 2 / phi t 0 x =
      cost (s / t) * phi (s / (2 - s / t)) 0 x := by
  have hc := div_pos hs (sub_pos.mpr h)
  have he : quadratic s 0 x + quadratic s 0 x - quadratic t 0 x =
      quadratic (s / (2 - s / t)) 0 x := by
    unfold quadratic
    field_simp [hs.ne', ht.ne', (sub_pos.mpr h).ne']
    ring
  rw [phi_eq hs, phi_eq ht, phi_eq hc, mul_pow, mul_div_mul_comm, constants hs ht h,
    sq (Real.exp _), ← Real.exp_add, ← Real.exp_sub, he, mul_assoc]

theorem integral_relative (hs : 0 < s) (ht : 0 < t) (h : s / t < 2) :
    (∫ x, relative s x ^ 2 / relative t x ∂gaussianReal 0 1) = cost (s / t) := by
  have hc := div_pos hs (sub_pos.mpr h)
  have he (x : ℝ) : gaussianPDFReal 0 1 x • (relative s x ^ 2 / relative t x) =
      cost (s / t) * phi (s / (2 - s / t)) 0 x := by
    have hw : 0 < phi 1 0 x := gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr one_pos).ne'
    have h' : gaussianPDFReal 0 1 x = phi 1 0 x := by rw [phi, Real.toNNReal_one]
    rw [smul_eq_mul, h', ← scalar_density hs ht h, relative, relative]
    field_simp [hw.ne']
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [he]
  rw [integral_const_mul]
  unfold phi
  rw [integral_gaussianPDFReal_eq_one _ (Real.toNNReal_pos.mpr hc).ne',
    mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio
end
