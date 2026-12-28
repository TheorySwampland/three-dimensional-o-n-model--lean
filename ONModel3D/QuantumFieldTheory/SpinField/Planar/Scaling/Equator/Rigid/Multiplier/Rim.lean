module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Edge
public import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The coordinate tanh(ζ/4) sends one edge of the strip into a real
diameter and the opposite edge onto the lower semicircle. Multiplying
a real polynomial by i gives zero real part on the diameter. On the
semicircle these real parts are exactly height times a polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Set Complex Polynomial
open scoped ComplexConjugate

def rim (r : ℝ) : ℂ := (1 - 2 * r : ℝ) - (height r : ℂ) * I

theorem continuous_rim : Continuous rim := by
  have hh := continuous_height
  unfold rim
  fun_prop

@[simp] theorem rim_re (r : ℝ) : (rim r).re = 1 - 2 * r := by simp [rim]

@[simp] theorem rim_im (r : ℝ) : (rim r).im = -height r := by simp [rim]

theorem rim_sq {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : normSq (rim r) = 1 := by
  simp only [normSq_apply, rim_re, rim_im]
  have h := Real.sq_sqrt (mul_nonneg hr.1 (sub_nonneg.mpr hr.2))
  unfold height
  nlinarith only [h]

theorem rim_norm {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : ‖rim r‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq, rim_sq hr, one_pow]

/-- A real polynomial with its constant term set to zero. -/
def anchor (p : ℝ[X]) := p - C (p.coeff 0)

theorem anchor_zero (p : ℝ[X]) : (anchor p).coeff 0 = 0 := by simp [anchor]

theorem anchor_im (p : ℝ[X]) (z : ℂ) :
    (aeval z (anchor p)).im = (aeval z p).im := by simp [anchor]

private theorem raise (p : ℝ[X]) (hp : p.coeff 0 = 0) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    aeval (rim r) (C (1 / 4 : ℝ) * (2 * p - X * p - divX p)) =
      (r : ℂ) * aeval (rim r) p := by
  have hd : aeval (rim r) (divX p) = conj (rim r) * aeval (rim r) p := by
    have he : X * divX p = p := by simpa [hp] using X_mul_divX_add p
    have h₁ : conj (rim r) * rim r = 1 := by rw [mul_comm, mul_conj, rim_sq hr, ofReal_one]
    conv_rhs => rhs; rw [← he, map_mul, aeval_X]
    rw [← mul_assoc, h₁, one_mul]
  have he : rim r + conj (rim r) = (2 : ℂ) * (1 - 2 * r) := by
    apply Complex.ext <;> simp
    ring
  rw [map_mul, aeval_C, map_sub, map_sub, map_mul, map_ofNat, map_mul, aeval_X, hd]
  change ((1 / 4 : ℝ) : ℂ) * _ = _
  push_cast
  linear_combination -(aeval (rim r) p) / 4 * he

def Represents (q p : ℝ[X]) : Prop :=
  p.coeff 0 = 0 ∧ ∀ r ∈ Icc (0 : ℝ) 1, -(aeval (rim r) p).im = height r * q.eval r

/-- Every polynomial moment is accessible by a bounded analytic
variation in the disk coordinate, with zero value at its center. -/
theorem represents (q : ℝ[X]) : ∃ p : ℝ[X], Represents q p := by
  induction q using Polynomial.induction_on with
  | C a =>
    refine ⟨C a * X, by simp, fun r _ => ?_⟩
    rw [map_mul, aeval_C, aeval_X, eval_C]
    change -((a : ℂ) * rim r).im = _
    rw [mul_im, ofReal_im, ofReal_re, rim_im, zero_mul, add_zero]
    ring
  | add q t hq ht =>
    obtain ⟨p, hp, h⟩ := hq
    obtain ⟨u, hu, k⟩ := ht
    refine ⟨p + u, by simp [hp, hu], fun r hr => ?_⟩
    rw [map_add, add_im, neg_add, h r hr, k r hr, eval_add, mul_add]
  | monomial n a ih =>
    obtain ⟨p, hp, h⟩ := ih
    refine ⟨anchor (C (1 / 4) * (2 * p - X * p - divX p)), anchor_zero _, fun r hr => ?_⟩
    rw [anchor_im, raise p hp hr, mul_im, ofReal_im, ofReal_re, zero_mul, add_zero,
      ← mul_neg, h r hr]
    simp only [eval_mul, eval_C, eval_pow, eval_X, pow_succ]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
