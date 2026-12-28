module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Decay.Definition
public import Mathlib.Algebra.Ring.GeomSum

/-!
# The fourth difference of transfer moments

A finite geometric sum bounds (m+1) u^m (1-u) on the full spectral
interval. Take m equal to the integer part of n/4 to estimate the
fourth-order filter, keeping the finite shift in the constant.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open Filter
open scoped Topology

/-- The spectral polynomial for the fourth centered difference, starting at n. -/
def fourth (n : ℕ) : C(UnitInterval,ℂ) :=
  monomial (n+4) - (4:ℂ) • monomial (n+3) + (6:ℂ) • monomial (n+2) -
    (4:ℂ) • monomial (n+1) + monomial n

theorem fourth_apply (n : ℕ) (u : UnitInterval) :
    fourth n u = (u.val:ℂ)^n * (1-(u.val:ℂ))^4 := by
  simp only [fourth, ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    monomial, ContinuousMap.coe_mk, smul_eq_mul, pow_add]
  ring

private theorem first_bound {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (m : ℕ) :
    ((m:ℝ)+1)*u^m*(1-u) ≤ 1 := by
  have h : ((m:ℝ)+1)*u^m ≤ ∑ i ∈ Finset.range (m+1), u^i := by
    calc
      _ = ∑ _i ∈ Finset.range (m+1), u^m := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        pow_le_pow_of_le_one hu hu' (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  exact (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hu')).trans
    ((geom_sum_mul_neg u _).trans_le (sub_le_self _ (pow_nonneg hu _)))

theorem fourth_bound (N n : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u^n * (1-u)^4 ≤ ((N:ℝ)+6)^4 / (1 + |(((N:ℤ)+n+2:ℤ):ℝ)|)^4 := by
  let m := n / 4
  have hmn : 4*m ≤ n := by unfold m; omega
  have hnm : n ≤ 4*m + 3 := by unfold m; omega
  have he : 1 + |(((N:ℤ)+n+2:ℤ):ℝ)| ≤ ((N:ℝ)+6)*((m:ℝ)+1) := by
    push_cast
    rw [abs_of_nonneg (by positivity)]
    have hh : (n:ℝ) ≤ 4*m+3 := by exact_mod_cast hnm
    nlinarith [Nat.cast_nonneg (α := ℝ) m, mul_nonneg
      (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) m)]
  have hpow : u^n ≤ (u^m)^4 := by
    rw [← pow_mul, Nat.mul_comm]
    exact pow_le_pow_of_le_one hu hu' hmn
  have hx := sub_nonneg.mpr hu'
  refine (le_div_iff₀ (by positivity)).mpr ?_
  calc
    _ ≤ (u^m)^4 * (1-u)^4 * (((N:ℝ)+6)*((m:ℝ)+1))^4 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hpow (by positivity))
        (pow_le_pow_left₀ (by positivity) he _) (by positivity) (by positivity)
    _ = (((N:ℝ)+6) * (((m:ℝ)+1)*u^m*(1-u)))^4 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left (first_bound hu hu' m) (by positivity :
        0 ≤ (N:ℝ)+6)).trans_eq (mul_one _)) 4

theorem norm_fourth (N n : ℕ) :
    ‖fourth n‖ ≤ ((N:ℝ)+6)^4 / (1 + |(((N:ℤ)+n+2:ℤ):ℝ)|)^4 := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun u => ?_
  rw [fourth_apply, norm_mul, norm_pow, norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg u.property.1,
    Real.norm_of_nonneg (sub_nonneg.mpr u.property.2)]
  exact fourth_bound N n u.property.1 u.property.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
