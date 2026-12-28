module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Legendre

/-! Legendre's differential equation in the shifted variable of the
crossing kernel. The eigenvalues are separated for distinct degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Polar

open Polynomial

def energy (l : ℕ) : ℝ := (l:ℝ) * ((l:ℝ)+1)

theorem energy_strict : StrictMono energy := by
  intro i j h
  have hl : (i:ℝ) < j := by exact_mod_cast h
  unfold energy
  nlinarith

private theorem recurrence (n k : ℕ) :
    ((k:ℤ)+1)^2 * (shiftedLegendre n).coeff (k+1) +
      ((n:ℤ)*(n+1) - k*(k+1)) * (shiftedLegendre n).coeff k = 0 := by
  have hx : ((k:ℤ)+1) * (n.choose (k+1):ℤ) =
      ((n:ℤ)-k) * (n.choose k:ℤ) := by
    have he : ((n : ℤ) + 1) * n.choose k =
        ((n.choose k : ℤ) + n.choose (k + 1)) * (k + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    linarith only [he]
  have hy : ((k:ℤ)+1) * ((n + (k+1)).choose n : ℤ) =
      (n+k+1:ℤ) * ((n+k).choose n : ℤ) := by
    have hh := Nat.choose_mul_succ_eq (n+k) n
    rw [show n + k + 1 - n = k + 1 by omega, Nat.add_assoc] at hh
    rw [mul_comm,mul_comm ((n:ℤ)+k+1)]
    exact_mod_cast hh.symm
  simp only [coeff_shiftedLegendre,pow_succ]
  linear_combination
    -(-1:ℤ)^k * (k+1) * ((n + (k+1)).choose n : ℤ) * hx -
    (-1:ℤ)^k * ((n:ℤ)-k) * n.choose k * hy

private theorem euler (p : ℤ[X]) (k : ℕ) :
    (X * derivative p).coeff k = p.coeff k * k := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

theorem equation (n : ℕ) :
    let p := shiftedLegendre n
    derivative (X * derivative p - X * (X * derivative p)) +
      C ((n:ℤ)*(n+1)) * p = 0 := by
  intro p
  ext k
  rw [coeff_zero,coeff_add,coeff_C_mul,coeff_derivative,coeff_sub,coeff_X_mul (X * _),
    euler,euler,Nat.cast_succ]
  unfold p
  linear_combination recurrence n k

theorem value (l : ℕ) (s : ℝ) :
    (s - s^2) * aeval s (derivative (derivative (shiftedLegendre l))) +
      (1-2*s) * aeval s (derivative (shiftedLegendre l)) =
      -energy l * aeval s (shiftedLegendre l) := by
  have h := congrArg (aeval s) (equation l)
  simp only [derivative_mul,derivative_X,map_add,map_sub,map_one,map_mul,
    aeval_X,map_zero,map_natCast] at h
  unfold energy
  linear_combination h

def leg (l : ℕ) (s : ℝ) := aeval ((1-s)/2) (shiftedLegendre l)

theorem leg_one (l : ℕ) : leg l 1 = 1 := by
  simp [leg,← coeff_zero_eq_aeval_zero',coeff_shiftedLegendre]

theorem leg_cos (l : ℕ) (t : ℝ) : leg l (Real.cos t) = Crossing.zonal l t := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Polar
end
