module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Budget
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The formal exponential of a sum of local potentials. Factorization
holds before any choice of truncation order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset PowerSeries

variable {A : Type} {S : Finset A} {f g D : Direction}

def tilt (f : Direction) := (PowerSeries.exp ℝ).subst f

theorem tilt_unit (hf : constantCoeff f = 0) : constantCoeff (tilt f) = 1 := by
  change MvPowerSeries.constantCoeff ((PowerSeries.exp ℝ).subst f) = 1
  rw [constantCoeff_subst_of_constantCoeff_zero (show MvPowerSeries.constantCoeff f = 0 from hf),
    constantCoeff_exp, map_one]

theorem tilt_derivative (hf : constantCoeff f = 0) :
    derivative (tilt f) = tilt f * derivative f := by
  rw [tilt, derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp]

theorem tilt_unique (hf : constantCoeff f = 0) (hg : constantCoeff g = 1)
    (hd : derivative g = g * derivative f) : tilt f = g := by
  ext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        tilt_unit hf, hg]
    | succ k =>
      apply mul_right_cancel₀ (by positivity : (k+1:ℝ) ≠ 0)
      rw [← coeff_derivative, ← coeff_derivative, tilt_derivative hf, hd, coeff_mul, coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      exact sum_congr rfl fun i hi => by rw [ih i (mem_range.mp hi)]

theorem tilt_zero : tilt 0 = 1 :=
  tilt_unique (map_zero _) (map_one _) (by rw [derivative_one, map_zero, mul_zero])

theorem tilt_add (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    tilt (f+g) = tilt f * tilt g := by
  refine tilt_unique (by rw [map_add, hf, hg, add_zero])
    (by rw [map_mul, tilt_unit hf, tilt_unit hg, one_mul]) ?_
  rw [Derivation.leibniz, tilt_derivative hf, tilt_derivative hg, map_add]
  simp only [smul_eq_mul]
  ring

theorem tilt_sum {P : A → Direction} (h : ∀ i ∈ S, constantCoeff (P i) = 0) :
    tilt (∑ i ∈ S, P i) = ∏ i ∈ S, tilt (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty, prod_empty, tilt_zero]
  | @insert i S hi ih =>
    have hs (j) (hj : j ∈ S) := h j (mem_insert_of_mem hj)
    rw [sum_insert hi, prod_insert hi, tilt_add (h i (mem_insert_self _ _))
      (by rw [map_sum]; exact sum_eq_zero hs), ih hs]

/-- Agreement with the finite exponential sum at every requested degree. -/
theorem tilt_coeff (hf : constantCoeff f = 0) {k j : ℕ} (hj : j ≤ k) :
    coeff j (tilt f) =
      coeff j (∑ i ∈ range (k+1), C (coeff i (PowerSeries.exp ℝ)) * f ^ i) := by
  rw [tilt, coeff_subst' (HasSubst.of_constantCoeff_zero' hf),
    finsum_eq_sum_of_support_subset _ (s := range (k+1)) ?_, map_sum]
  · exact sum_congr rfl fun i _ => by rw [coeff_C_mul, smul_eq_mul]
  intro i hi
  simp only [Function.mem_support, smul_eq_mul] at hi
  by_contra hu
  have h₀ : j < i := hj.trans_lt (lt_of_not_ge (mt mem_range_succ_iff.mpr hu))
  exact hi (by rw [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) i) j h₀, mul_zero])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
