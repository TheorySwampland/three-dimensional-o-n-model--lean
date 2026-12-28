module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! A formal controlled trajectory acts multiplicatively on an
algebra of observations if the directional operators are derivations.
This applies both to the original lift and to a second formal flow. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Rank

open PowerSeries

variable {ι α R : Type} [Fintype ι] [CommRing α] [Algebra ℂ α]
    [CommRing R] [IsDomain R] [CharZero R] [Algebra ℂ R]

theorem trajectory_hom (seed : α →ₐ[ℂ] R) (D : ι → Derivation ℂ α α)
    (v : ι → PowerSeries R) (Y : α → PowerSeries R)
    (h0 : ∀ z, constantCoeff (Y z) = seed z)
    (h : ∀ z, derivative (Y z) = ∑ i, Y (D i z) * v i) :
    ∃ φ : α →ₐ[ℂ] PowerSeries R, ∀ z, φ z = Y z := by
  have prop (f g : PowerSeries R) (n : ℕ) (hd : coeff n (derivative f) = coeff n (derivative g)) :
      coeff (n+1) f = coeff (n+1) g := by
    rw [coeff_derivative,coeff_derivative] at hd
    exact mul_right_cancel₀ (by rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hd
  have hadd (z w) : Y (z+w) = Y z + Y w := by
    ext n
    induction n using Nat.strong_induction_on generalizing z w with
    | ind n ih =>
      cases n with
      | zero => rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
          map_add,h0,h0,h0,map_add]
      | succ n =>
        apply prop
        rw [map_add,h,h,h,← Finset.sum_add_distrib,map_sum,map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_add,← add_mul,coeff_mul,coeff_mul]
        refine Finset.sum_congr rfl fun d hd => ?_
        have := Finset.mem_antidiagonal.mp hd
        rw [ih d.1 (by omega)]
  have hz : Y 0 = 0 := by
    have he := hadd 0 0
    rw [zero_add] at he
    exact add_left_cancel ((add_zero _).trans he).symm
  have hmul (z w) : Y (z*w) = Y z * Y w := by
    ext n
    induction n using Nat.strong_induction_on generalizing z w with
    | ind n ih =>
      cases n with
      | zero => rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
          map_mul,h0,h0,h0,map_mul]
      | succ n =>
        apply prop
        rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h,h,h,Finset.mul_sum,Finset.mul_sum,
          ← Finset.sum_add_distrib,map_sum,map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hadd,← mul_assoc,← mul_assoc,
          ← add_mul,coeff_mul,coeff_mul]
        refine Finset.sum_congr rfl fun d hd => ?_
        have := Finset.mem_antidiagonal.mp hd
        rw [map_add,map_add,ih d.1 (by omega),ih d.1 (by omega)]
  have hc (c : ℂ) : Y (algebraMap ℂ α c) = algebraMap ℂ (PowerSeries R) c := by
    rw [PowerSeries.algebraMap_apply (A := R)]
    apply derivative.ext
    · simp only [h,Derivation.map_algebraMap,hz,zero_mul,Finset.sum_const_zero,derivative_C]
    rw [h0,constantCoeff_C,seed.commutes]
  refine ⟨{ toFun := Y
            map_add' := hadd
            map_mul' := hmul
            map_zero' := hz
            map_one' := by simpa using hc 1
            commutes' := hc },fun _ => rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Rank
