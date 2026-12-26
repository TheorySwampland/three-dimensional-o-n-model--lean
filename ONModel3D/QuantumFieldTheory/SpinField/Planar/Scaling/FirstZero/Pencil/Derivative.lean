module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Response
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp

/-! Marking one copy of the original positive source differentiates
the radial series. At a zero of order m, only the term with all m−1
derivatives on this response survives in the product with the radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Collision

variable {μ : FieldLaw 2} {A : Source}

theorem coeff_base (μ : FieldLaw 2) (A : Source) (j : ℕ) :
    coeff μ A (A 0) j 1 = coefficient μ A (j+1) * ((j+1 : ℕ) : ℂ) := by
  rw [coeff, word, List.replicate_append_replicate, coefficient, Nat.factorial_succ j,
    Nat.factorial_one, Nat.cast_one, mul_one, Nat.cast_mul]
  have hj : ((j+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp

theorem response_base (hm : RegularLaw μ) (ha : Valid A) :
    response μ A (A 0) = deriv (series μ A) := by
  funext w
  have hs : HasSum (fun j : ℕ => deriv (fun z : ℂ => coefficient μ A j * z^j) w)
      (deriv (series μ A) w) := by
    refine Complex.hasSum_deriv_of_summable_norm
      (F := fun j z => coefficient μ A j * z^j)
      (Real.summable_pow_div_factorial (‖moment μ [A 0] [A 1]‖ * (‖w‖ + 1)))
      (fun j => by fun_prop) Metric.isOpen_ball ?_ (Metric.mem_ball_self zero_lt_one)
    intro j z hz
    rw [norm_mul, norm_pow, mul_pow, ← div_mul_eq_mul_div]
    exact mul_le_mul (coefficient_bound hm ha j)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_lt_of_mem_ball hz).le _) (by positivity) (by positivity)
  have hd (j : ℕ) : deriv (fun z : ℂ => coefficient μ A j * z^j) w =
      coefficient μ A j * (j * w^(j-1)) := ((hasDerivAt_pow j w).const_mul _).deriv
  rw [← hasSum_nat_add_iff' 1] at hs
  simp only [Finset.sum_range_one, hd, Nat.cast_zero, zero_mul, mul_zero, sub_zero,
    Nat.add_sub_cancel, ← mul_assoc, ← coeff_base] at hs
  exact hs.tsum_eq

private theorem product_at_zero {f : ℂ → ℂ} {z : ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (hz : ∀ j < n+1, iteratedDeriv j f z = 0) :
    iteratedDeriv n (fun w => w * deriv f w) z = z * iteratedDeriv (n+1) f z := by
  rw [iteratedDeriv_fun_mul (n := n) (x := z) (f := fun w => w)
    contDiffAt_id hf.deriv.contDiff.contDiffAt]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
      Nat.sub_zero, ← iteratedDeriv_succ']
  intro i hi hne
  rw [Finset.mem_range] at hi
  rw [← iteratedDeriv_succ', hz _ (by omega), mul_zero]

theorem slope_base (hm : RegularLaw μ) (ha : Valid A) (hp : 0 < first μ A) :
    slope μ A (multiplicity μ A - 1) (position μ A) (A 0) ≠ 0 := by
  obtain ⟨hpos,hzero,hne⟩ := Branch.order_spec (series_entire hm ha)
    (by rw [series_zero hm ha]; exact one_ne_zero) (at_position hm ha hp)
  have he : multiplicity μ A - 1 + 1 = multiplicity μ A := Nat.sub_add_cancel hpos
  rw [slope, response_base hm ha, product_at_zero (series_entire hm ha) (by rw [he]; exact hzero), he]
  exact mul_ne_zero (position_ne hp) hne

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
