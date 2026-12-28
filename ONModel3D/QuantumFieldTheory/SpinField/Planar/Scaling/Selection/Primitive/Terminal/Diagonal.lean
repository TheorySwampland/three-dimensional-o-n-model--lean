module

public import UniqueCFT.Analysis.Rigidity.Approx.OneVariable
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Algebra.Polynomial.Roots

/-! Restricting a two-parameter formal series to s = c t^(N+1).
At each fixed total degree the answer is a polynomial in c. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal

open PowerSeries
open UniqueCFT.Rigidity.Approx (optionEquivLeft_rename_some subst_rename_some)

abbrev Series := PowerSeries ℂ
abbrev Plane := PowerSeries Series

variable (N : ℕ) (c : ℂ)

def coordinates : Option Unit → MvPowerSeries Unit ℂ
  | none => C c * X^(N+1)
  | some i => MvPowerSeries.X i

theorem centered (i : Option Unit) :
    MvPowerSeries.constantCoeff (coordinates N c i) = 0 := by
  cases i with
  | none =>
    change PowerSeries.constantCoeff (C c * X^(N+1)) = 0
    rw [map_mul,map_pow,constantCoeff_X,zero_pow (Nat.succ_ne_zero _),mul_zero]
  | some i => exact MvPowerSeries.constantCoeff_X _

def diagonal : Plane →ₐ[ℂ] Series :=
  (MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero (centered N c))).comp
    (MvPowerSeries.optionEquivLeft Unit ℂ).symm.toAlgHom

theorem diagonal_C (x : Series) : diagonal N c (C x) = x := by
  change MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero
    (centered N c)) ((MvPowerSeries.optionEquivLeft Unit ℂ).symm
    (C (x : MvPowerSeries Unit ℂ))) = x
  rw [← optionEquivLeft_rename_some,AlgEquiv.symm_apply_apply,
    MvPowerSeries.substAlgHom_apply,subst_rename_some (centered N c)]
  exact congrFun MvPowerSeries.subst_self x

theorem diagonal_X : diagonal N c X = C c * X^(N+1) := by
  change MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero
    (centered N c)) ((MvPowerSeries.optionEquivLeft Unit ℂ).symm
    PowerSeries.X) = _
  rw [← MvPowerSeries.optionEquivLeft_X_none,AlgEquiv.symm_apply_apply,
    MvPowerSeries.substAlgHom_X]
  rfl

private theorem tail (d : ℕ) (p : Plane) :
    X^(d+1) ∣ p - ∑ j ∈ Finset.range (d+1), C (coeff j p) * X^j := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub,map_sum,Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr hm)]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl,sub_self]
  exact fun j _ hj => by rw [coeff_C_mul_X_pow,ite_eq_right hj.symm]

theorem coeff_diagonal (d : ℕ) (p : Plane) :
    coeff d (diagonal N c p) = ∑ j ∈ Finset.range (d+1),
      (if (N+1)*j ≤ d then coeff (d-(N+1)*j) (coeff j p) else 0) * c^j := by
  have h := map_dvd (diagonal N c) (tail d p)
  rw [map_pow,diagonal_X] at h
  have hd : X^(d+1) ∣ _ := (pow_dvd_pow_of_dvd
    (dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero _)) (C c)) (d+1)).trans h
  have he := X_pow_dvd_iff.mp hd d (Nat.lt_succ_self d)
  rw [map_sub,map_sub,sub_eq_zero,map_sum,map_sum] at he
  rw [he]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,diagonal_C,map_pow,diagonal_X,mul_pow,← pow_mul,← map_pow,← mul_assoc,
    coeff_mul_X_pow',coeff_mul_C]
  split
  · rfl
  rw [zero_mul]

theorem constant_diagonal (p : Plane) :
    constantCoeff (diagonal N c p) = constantCoeff (constantCoeff p) := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_diagonal]
  simp [coeff_zero_eq_constantCoeff_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal
end
