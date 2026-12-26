module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Sharp.Factor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! In the single-end polynomial of kelvin/descent.md, equality in
the second-coefficient bound forces every slope to be 1/d. The degree
bound alone allows zero slopes until equality is imposed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Polynomial

variable {d : ℕ} {p : ℝ[X]}

theorem variance (hd : 0 < d) (hp : p.Splits) (hk : p.natDegree ≤ d)
    (h0 : p.coeff 0 = 1) (h1 : p.coeff 1 = 1) :
    ∃ a : Fin d → ℝ, p = ∏ i, (1 + C (a i) * X) ∧
      ∑ i, (a i - (d : ℝ)⁻¹)^2 = 1 - (d : ℝ)⁻¹ - 2 * p.coeff 2 := by
  obtain ⟨a, ha⟩ := factors hp hk h0
  obtain ⟨_, hs, hq⟩ := factor_coeff a
  rw [← ha, h1] at hs
  rw [← ha, ← hs] at hq
  have he : (d : ℝ) * ((d : ℝ)⁻¹)^2 = (d : ℝ)⁻¹ := by
    rw [sq, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), one_mul]
  refine ⟨a, ha, ?_⟩
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, he]
  linarith only [hq]

theorem second_le (hd : 0 < d) (hp : p.Splits) (hk : p.natDegree ≤ d)
    (h0 : p.coeff 0 = 1) (h1 : p.coeff 1 = 1) :
    2 * p.coeff 2 ≤ 1 - (d : ℝ)⁻¹ := by
  obtain ⟨a, _, hv⟩ := variance hd hp hk h0 h1
  exact sub_nonneg.mp ((Finset.sum_nonneg fun i _ => sq_nonneg _).trans_eq hv)

theorem sharp (hd : 0 < d) (hp : p.Splits) (hk : p.natDegree ≤ d)
    (h0 : p.coeff 0 = 1) (h1 : p.coeff 1 = 1)
    (h2 : 2 * p.coeff 2 = 1 - (d : ℝ)⁻¹) : p = base d ^ d := by
  obtain ⟨a, ha, hv⟩ := variance hd hp hk h0 h1
  rw [h2, sub_self] at hv
  have he (i : Fin d) : a i = (d : ℝ)⁻¹ :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hv i (Finset.mem_univ i)))
  rw [ha]
  simp_rw [he]
  exact Fin.prod_const d (base d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
