module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Derivative

/-! A single marked test enters each discrepancy linearly. Marking
the original positive window differentiates the radial series. The
constant coefficients are both one, so the resulting identities
determine the coefficients successively. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Critical Collision Pencil

theorem discrepancy_add {μ η : FieldLaw 2} (hm : RegularLaw μ) (hn : RegularLaw η)
    (T : RealTest →ₗ[ℝ] RealTest) (A : Source) (n : ℕ) (f g : RealTest) :
    discrepancy μ η T A n (f+g) = discrepancy μ η T A n f + discrepancy μ η T A n g := by
  simp only [discrepancy, cross, map_add, coeff_add_one hm, coeff_add_one hn,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem discrepancy_smul (μ η : FieldLaw 2) (T : RealTest →ₗ[ℝ] RealTest) (A : Source)
    (n : ℕ) (t : ℝ) (f : RealTest) :
    discrepancy μ η T A n (t • f) = (t : ℂ) * discrepancy μ η T A n f := by
  simp only [discrepancy, cross, map_smul, coeff_smul_one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem constant_eq (μ : FieldLaw 2) (A : Source) : coefficient μ A 0 = 1 := by
  simp [coefficient, moment]

theorem coefficient_eq (μ η : FieldLaw 2) (T : RealTest →ₗ[ℝ] RealTest) (A : Source)
    (he : ∀ n, discrepancy μ η T A n (A 0) = 0) (n : ℕ) :
    coefficient μ A n = coefficient η (T ∘ A) n := by
  have hbase (j : ℕ) : coeff η (T ∘ A) (T (A 0)) j 1 =
      coefficient η (T ∘ A) (j+1) * ((j+1 : ℕ) : ℂ) :=
    coeff_base η (T ∘ A) j
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [constant_eq, constant_eq]
    | succ n =>
      have h := he n
      simp only [discrepancy, cross, hbase, coeff_base] at h
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n))] at h
      · rw [constant_eq, constant_eq, Nat.sub_zero, one_mul, one_mul, sub_eq_zero] at h
        exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) h
      · intro i hi hi₀
        rw [Finset.mem_range] at hi
        rw [ih i hi, ih (n-i+1) (by omega), sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local
