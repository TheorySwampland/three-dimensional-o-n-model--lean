module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Disk.Functional

/-! # Agreement on monomials before uniform approximation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open MeasureTheory StatisticalMechanics

namespace Disk

def X : C(Square, ℝ) := ⟨fun p => p.1.val, continuous_subtypeVal.comp continuous_fst⟩

def Y : C(Square, ℝ) := ⟨fun p => p.2.val, continuous_subtypeVal.comp continuous_snd⟩

theorem horizontal_monomial (i j : Fin 2) (n m : ℕ) :
    horizontal i j (X^n * Y^m) = moment i j (n+2) m / (n+1) := by
  rw [horizontal_apply _ _ _ (fun x y => x^n * y^m) (by
    intro x y
    simp [X,Y])]
  unfold moment
  rw [← integral_div]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [mul_pow, intervalIntegral.integral_mul_const, integral_pow,
    one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
  ring

theorem radial_monomial (i j : Fin 2) (n m : ℕ) :
    radial i j (X^n * Y^m) = moment i j n m / (n + m + 2) := by
  rw [radial_apply _ _ _ (fun x y => x^n * y^m) (by
    intro x y
    simp [X,Y])]
  have he (p : ℝ) (σ : Spin 2) :
      (p * σ.val i)^n * (p * σ.val j)^m =
        p^(n+m) * ((σ.val i)^n * (σ.val j)^m) := by rw [mul_pow, mul_pow, pow_add]; ring
  simp only [he, integral_const_mul]
  have he' (p : ℝ) : p * (p^(n+m) * moment i j n m) =
      p^(n+m+1) * moment i j n m := by rw [pow_succ']; ring
  change (∫ p in (0:ℝ)..1, p * (p^(n+m) * moment i j n m)) = _
  simp only [he', intervalIntegral.integral_mul_const, integral_pow,
    one_pow, zero_pow (Nat.succ_ne_zero (n+m+1)), sub_zero, Nat.cast_add, Nat.cast_one]
  rw [div_mul_eq_mul_div, one_mul, add_assoc _ (1:ℝ) 1, one_add_one_eq_two]

theorem monomial {i j : Fin 2} (hij : i ≠ j) (n m : ℕ) :
    horizontal i j (X^n * Y^m) = radial i j (X^n * Y^m) := by
  rw [horizontal_monomial, radial_monomial, div_eq_div_iff (by positivity) (by positivity),
    mul_comm, recurrence hij, mul_comm]

end Disk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
