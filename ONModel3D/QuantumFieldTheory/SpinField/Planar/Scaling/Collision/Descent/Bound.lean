module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle.Root
import Mathlib.Tactic.FieldSimp

/-! Reciprocal-root control of a real-rooted pencil. The second
coefficient cannot have a linear term in the parameter, because its
upper bound holds on both sides of zero. Every coefficient of order k
then has a bound proportional to the k-th power of the parameter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Polynomial Filter NonGaussian.LeeYang
open StatisticalMechanics.PhaseDiagram.Decay.Far.Settle (coeff_le_mul)
open scoped Topology

private theorem second_le {p : ℝ[X]} (hs : p.Splits) (hb : p.coeff 0 ≠ 0) :
    2 * (p.coeff 0 * p.coeff 2) ≤ p.coeff 1 ^ 2 := by
  let q := C (p.coeff 0)⁻¹ * p
  have hq : q.Splits := (Splits.C _).mul hs
  have h0 : q.eval 0 = 1 := by
    rw [show q = C (p.coeff 0)⁻¹ * p from rfl,eval_mul,eval_C,← coeff_zero_eq_eval_zero,
      inv_mul_cancel₀ hb]
  obtain ⟨k,r,hr⟩ := powerSum_of_splits hq h0
  have he : powerSum q.coeff 1 = q.coeff 1 ^ 2 - 2 * q.coeff 2 := by
    rw [powerSum_eq,Finset.sum_range_one,powerSum_eq]
    simp
    ring
  have h : 0 ≤ q.coeff 1 ^ 2 - 2 * q.coeff 2 := by
    rw [← he,hr]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold q at h
  rw [coeff_C_mul,coeff_C_mul] at h
  have hh := mul_nonneg (sq_nonneg (p.coeff 0)) h
  field_simp at hh
  linarith only [hh]

private theorem linear_eq_zero {b x y z : ℝ} (hb : b ≠ 0)
    (h : ∀ r : ℝ, r ≠ 0 → 2 * (b * (r*y + r^2*z)) ≤ (r*x)^2) : y = 0 := by
  have ht : Tendsto (fun r : ℝ => r * (x^2 - 2*b*z)) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul] using hid.mul_const (x^2 - 2*b*z)
  have hz : |2*b*y| ≤ 0 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    rw [abs_le]
    constructor
    · rw [← mul_le_mul_iff_right₀ hr']
      linarith only [h (-r) (neg_ne_zero.mpr hr'.ne')]
    · rw [← mul_le_mul_iff_right₀ hr']
      linarith only [h r hr'.ne']
  exact (mul_eq_zero.mp (abs_nonpos_iff.mp hz)).resolve_left (mul_ne_zero two_ne_zero hb)

theorem bound {p : ℝ → ℝ[X]} (hs : ∀ r : ℝ, r ≠ 0 → (p r).Splits)
    {b x y z : ℝ} (hb : b ≠ 0) (h0 : ∀ r, (p r).coeff 0 = b)
    (h1 : ∀ r, (p r).coeff 1 = r*x) (h2 : ∀ r, (p r).coeff 2 = r*y + r^2*z) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, r ≠ 0 → ∀ k : ℕ, |(p r).coeff k| ≤ |b| * (C * |r|)^k := by
  have hne (r) : (p r).coeff 0 ≠ 0 := by rw [h0]; exact hb
  have hy : y = 0 := linear_eq_zero (x := x) (z := z) hb fun r hr => by
    simpa only [h0,h1,h2] using second_le (hs r hr) (hne r)
  subst y
  let C := Real.sqrt ((|2*x^2 - 2*b*z| + 1) / b^2)
  have hc : 0 < C := Real.sqrt_pos.mpr (by positivity)
  have he : 2*x^2 - 2*b*z ≤ C^2 * b^2 := by
    unfold C
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (pow_ne_zero _ hb)]
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨C,hc,fun r hr k => ?_⟩
  rw [← h0 r]
  refine coeff_le_mul (hs r hr) (hne r) (mul_nonneg hc.le (abs_nonneg r)) ?_ k
  rw [h0,h1,h2,mul_pow C,sq_abs]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg r)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
