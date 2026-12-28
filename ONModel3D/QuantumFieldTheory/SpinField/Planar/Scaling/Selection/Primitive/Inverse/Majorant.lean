module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Inverse.Mass
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The differentiated geometric series gives a positive scalar system
with factorial initial data. Its zeroth row has uniformly bounded mass.
No bound uniform in the number of differentiations is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Inverse

open PowerSeries

variable {P : Scalar} {c : ℝ}

theorem geometric_initial (h : constantCoeff P = 0) : constantCoeff (geometric P) = 1 := by
  have hg := congrArg constantCoeff (relation h)
  rwa [map_add,map_one,map_mul,h,zero_mul,add_zero] at hg

theorem geometric_derivative (h : constantCoeff P = 0) :
    derivative (geometric P) = geometric P ^ 2 * derivative P := by
  let R := geometric P
  have he : (1-P) * R = 1 := by
    rw [sub_mul,one_mul,sub_eq_iff_eq_add]
    exact relation h
  have hd : derivative R = P * derivative R + R * derivative P := by
    have hh := congrArg (fun x : Scalar => derivative x) (relation h)
    simpa only [map_add,derivative_one,Derivation.leibniz,smul_eq_mul,zero_add] using hh
  calc
    derivative R = (1-P)*R*derivative R := by rw [he,one_mul]
    _ = R * (derivative R - P * derivative R) := by ring
    _ = R ^ 2 * derivative P := by rw [sub_eq_iff_eq_add'.mpr hd]; ring

def major (c : ℝ) (P : Scalar) (l : ℕ) : Scalar :=
  C (c^(l+1) * l.factorial) * geometric (C c * P) ^ (l+1)

theorem initial (h : constantCoeff P = 0) (c : ℝ) (l : ℕ) :
    constantCoeff (major c P l) = c^(l+1) * l.factorial := by
  have hz : constantCoeff (C c * P) = 0 := by rw [map_mul,h,mul_zero]
  rw [major,map_mul,constantCoeff_C,map_pow,geometric_initial hz,one_pow,mul_one]

theorem positive_major (h : constantCoeff P = 0) (hp : Positive P)
    (hc : 0 ≤ c) (l : ℕ) : Positive (major c P l) := by
  have hz : constantCoeff (C c * P) = 0 := by rw [map_mul,h,mul_zero]
  exact (Positive.C (by positivity)).mul
    ((positive_geometric ((Positive.C hc).mul hp) hz).pow _)

theorem small_major (h : constantCoeff P = 0) (hp : Positive P) (hc : 0 < c)
    (hs : Small P (1/(2*c))) : Small (major c P 0) (2*c) := by
  have hz : constantCoeff (C c * P) = 0 := by rw [map_mul,h,mul_zero]
  have hl : Small (C c * P) (1/2) := by
    intro N
    rw [mass_scale]
    refine (mul_le_mul_of_nonneg_left (hs N) hc.le).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    exact le_of_eq (by ring)
  intro N
  have hg := small_geometric ((Positive.C hc.le).mul hp) hz hl N
  simp only [major,Nat.zero_add,pow_one,Nat.factorial_zero,Nat.cast_one,mul_one,mass_scale]
  exact (mul_le_mul_of_nonneg_left hg hc.le).trans_eq (mul_comm _ _)

theorem major_derivative (h : constantCoeff P = 0) (c : ℝ) (l : ℕ) :
    derivative (major c P l) = major c P (l+1) * derivative P := by
  have hz : constantCoeff (C c * P) = 0 := by rw [map_mul,h,mul_zero]
  unfold major
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_C,mul_zero,add_zero,
    derivative_pow,Nat.add_sub_cancel,geometric_derivative hz,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,derivative_C,mul_zero,add_zero,Nat.factorial_succ]
  simp only [Nat.cast_mul,Nat.cast_succ,map_mul,map_add,map_natCast,map_one,map_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Inverse
end
