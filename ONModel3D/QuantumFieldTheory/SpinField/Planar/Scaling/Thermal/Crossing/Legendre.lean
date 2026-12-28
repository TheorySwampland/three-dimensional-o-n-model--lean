module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Angular
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination

/-! The Fourier angular weights in the radial blocks equal the ordinary
Legendre polynomial. Mathlib uses the shifted variable `(1 - cos θ)/2`.
The derivative recurrence for that polynomial matches the exact angular
step on Fourier modes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Polynomial Real Finset

private theorem legendre_coeff (n k : ℕ) :
    ((n : ℤ) + 1) * (shiftedLegendre (n + 1)).coeff (k + 1) =
      ((n : ℤ) + 1) * ((shiftedLegendre n).coeff (k + 1) - 2 * (shiftedLegendre n).coeff k) +
      2 * ((shiftedLegendre n).coeff (k + 1) * (k + 1) - (shiftedLegendre n).coeff k * k) := by
  have hu : ((n : ℤ) + 1) * n.choose k =
      ((n.choose k : ℤ) + n.choose (k + 1)) * (k + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have hd : ((n + k).choose n : ℤ) * (n + k + 1 : ℤ) =
      ((n + (k + 1)).choose n : ℤ) * (k + 1) := by
    have h := Nat.choose_mul_succ_eq (n + k) n
    rw [show n + k + 1 - n = k + 1 by omega, Nat.add_assoc] at h
    exact_mod_cast h
  have he : (n + k + 2 : ℤ) * ((n + (k + 1)).choose n : ℤ) =
      ((n + 1 + (k + 1)).choose (n + 1) : ℤ) * (n + 1) := by
    have h := Nat.add_one_mul_choose_eq (n + (k + 1)) n
    rw [show n + (k + 1) + 1 = n + 1 + (k + 1) by omega] at h
    have he := congrArg (fun a : ℕ => (a : ℤ)) h
    push_cast at he
    linear_combination he
  simp only [coeff_shiftedLegendre, pow_succ, Nat.choose_succ_succ' n k, Nat.cast_add]
  linear_combination
    (-1 : ℤ) ^ k * ((n.choose k : ℤ) + n.choose (k + 1)) * he +
    2 * (-1 : ℤ) ^ k * n.choose k * hd -
    (-1 : ℤ) ^ k * ((n + (k + 1)).choose n : ℤ) * hu

private theorem euler_coeff (p : ℤ[X]) (k : ℕ) :
    (X * derivative p).coeff k = p.coeff k * k := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

private theorem shifted_step (n : ℕ) :
    C ((n : ℤ) + 1) * shiftedLegendre (n + 1) =
      C ((n : ℤ) + 1) * (shiftedLegendre n - C 2 * (X * shiftedLegendre n)) +
        C 2 * (X * derivative (shiftedLegendre n) - X * (X * derivative (shiftedLegendre n))) := by
  ext k
  cases k with
  | zero => simp [coeff_shiftedLegendre]
  | succ k =>
    rw [coeff_C_mul, coeff_add, coeff_C_mul, coeff_sub, coeff_C_mul, coeff_X_mul,
      coeff_C_mul, coeff_sub, coeff_X_mul (X * _), euler_coeff, euler_coeff, Nat.cast_succ]
    exact legendre_coeff n k

/-- The standard Legendre polynomial at the polar angle `θ`. -/
def zonal (l : ℕ) (θ : ℝ) : ℝ := aeval ((1 - cos θ) / 2) (shiftedLegendre l)

private theorem zonal_step (l : ℕ) (θ : ℝ) :
    ((l : ℝ) + 1) * zonal (l + 1) θ = ((l : ℝ) + 1) * cos θ * zonal l θ +
      sin θ * deriv (zonal l) θ := by
  let x : ℝ := (1 - cos θ) / 2
  have hd : HasDerivAt (fun u => (1 - cos u) / 2) (sin θ / 2) θ := by
    simpa only [neg_neg] using ((Real.hasDerivAt_cos θ).const_sub 1).div_const 2
  have hz : deriv (zonal l) θ = aeval x (derivative (shiftedLegendre l)) * (sin θ / 2) :=
    (((shiftedLegendre l).hasDerivAt_aeval x).comp_of_eq θ hd rfl).deriv
  have ht := congrArg (aeval x) (shifted_step l)
  simp only [map_mul, map_add, map_sub, map_natCast, map_one, map_ofNat, aeval_X] at ht
  rw [hz]
  change ((l : ℝ) + 1) * aeval x (shiftedLegendre (l + 1)) =
    ((l : ℝ) + 1) * cos θ * aeval x (shiftedLegendre l) + _
  rw [ht]
  have he : cos θ = 1 - 2 * x := by dsimp [x]; ring
  have hs : sin θ ^ 2 = 4 * x * (1 - x) := by
    rw [Real.sin_sq, he]
    ring
  rw [he]
  linear_combination -(aeval x (derivative (shiftedLegendre l)) / 2) * hs

private def polar (l : ℕ) (θ : ℝ) : ℝ := angular l (fun m => cos (m * θ))

private theorem polar_deriv (l : ℕ) (θ : ℝ) :
    deriv (polar l) θ = angular l (fun m => -sin (m * θ) * m) := by
  apply HasDerivAt.deriv
  unfold polar angular
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_)
  exact (Real.hasDerivAt_cos _).comp θ (hasDerivAt_const_mul _)

private theorem polar_step (l : ℕ) (θ : ℝ) :
    ((l : ℝ) + 1) * polar (l + 1) θ = ((l : ℝ) + 1) * cos θ * polar l θ +
      sin θ * deriv (polar l) θ := by
  have he (m : ℝ) :
      ((l : ℝ) + 1 - m) * cos ((m - 1) * θ) + ((l : ℝ) + 1 + m) * cos ((m + 1) * θ) =
      (2 * (l + 1 : ℝ) * cos θ) * cos (m * θ) + (2 * sin θ) * (-sin (m * θ) * m) := by
    rw [sub_mul m, add_mul m, one_mul, Real.cos_sub, Real.cos_add]
    ring
  have h := angular_step l (fun m => cos (m * θ))
  simp only [he, angular_add, angular_mul] at h
  rw [polar_deriv, polar, polar]
  linear_combination h / 2

/-- The Legendre component in the Euclidean four-point function is
exactly the central-binomial Fourier average used by the integer test. -/
theorem angular_cos (l : ℕ) (θ : ℝ) :
    angular l (fun m => cos (m * θ)) = zonal l θ := by
  change polar l θ = zonal l θ
  induction l generalizing θ with
  | zero => simp [polar, angular, zonal, shiftedLegendre]
  | succ l ih =>
    apply mul_left_cancel₀ (by positivity : (l : ℝ) + 1 ≠ 0)
    rw [polar_step, zonal_step, funext ih]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
