module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Mode
import Mathlib.Algebra.BigOperators.Intervals

/-! Complex continuation of a single Legendre block. On the physical
slice the two coordinates are conjugates. On the real slice they are
independent and give the split radial mode used by the certificate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Branch

open Finset Complex
open scoped ComplexConjugate

def average (l : ℕ) (f : ℝ → ℂ) : ℂ :=
  (((4 ^ l : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i ∈ range (l + 1),
    ((((i.centralBinom : ℝ) * ((l - i).centralBinom : ℝ)) : ℝ) : ℂ) * f (l - 2 * (i : ℝ))

theorem average_real (l : ℕ) (f : ℝ → ℝ) :
    average l (fun m => (f m : ℂ)) = ↑(angular l f) := by
  simp only [average, angular, ofReal_mul, ofReal_sum]

theorem average_reflect (l : ℕ) (f : ℝ → ℂ) :
    average l (fun m => f (-m)) = average l f := by
  unfold average
  congr 1
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hi', Nat.cast_sub hi']
  rw [show -((l : ℝ) - 2 * (l - (i : ℝ))) = l - 2 * (i : ℝ) by ring, mul_comm
    ((l - i).centralBinom : ℝ)]

theorem average_conj (l : ℕ) (f : ℝ → ℂ) (h : ∀ m, f (-m) = conj (f m)) :
    average l f = ↑(angular l fun m => (f m).re) := by
  have hc : conj (average l f) = average l f := by
    conv_rhs => rw [← average_reflect]
    simp only [average, h, map_mul, map_sum, conj_ofReal]
  have he : (average l f).re = angular l (fun m => (f m).re) := by
    simp only [average, angular, re_sum, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [← he, conj_eq_iff_re.mp hc]

theorem norm_average_le (l : ℕ) (f : ℝ → ℂ) {C : ℝ}
    (h : ∀ m : ℝ, -(l : ℝ) ≤ m → m ≤ l → ‖f m‖ ≤ C) : ‖average l f‖ ≤ C := by
  have hb := abs_angular_le l (fun m => ‖f m‖) (C := C)
    (fun m hm hn => by rw [abs_of_nonneg (norm_nonneg _)]; exact h m hm hn)
  refine le_trans ?_ ((le_abs_self _).trans hb)
  unfold average angular
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (4 ^ l : ℝ)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- Exponent with separate complex coordinates and real Fourier index. -/
def exponent (Δ E m : ℝ) (z w : ℂ) : ℂ :=
  ((E + m : ℝ) : ℂ) * phi z + ((E - m : ℝ) : ℂ) * phi w - ((2 * Δ : ℝ) : ℂ) * (z + w)

def wave (Δ : ℝ) (z w : ℂ) (x : ℝ × ℕ) : ℂ :=
  average x.2 fun m => exp (exponent Δ x.1 m z w)

/-- Real physical block with radius `‖ρ‖` and angle `arg ρ`. The factor
at the self-dual radius is already in the spectral measure. -/
def physicalMode (Δ : ℝ) (z : ℂ) (x : ℝ × ℕ) : ℝ :=
  Real.exp (x.1 * (Real.log ‖rho z‖ - Real.log (radius 0)) - 4 * Δ * z.re) *
    angular x.2 (fun m => Real.cos (m * (rho z).arg))

theorem wave_real (Δ t u : ℝ) (x : ℝ × ℕ) :
    wave Δ t u x = ↑(mixed Δ (0, 0) (t, u) x) := by
  simp only [wave, mixed, iteratedDeriv_zero, ← average_real]
  apply congrArg (average x.2)
  funext m
  rw [leg, leg, ← Real.exp_add, ofReal_exp, exponent, phi_real, phi_real]
  push_cast
  congr 1
  ring

theorem Regular.wave_physical {z : ℂ} (h : Regular z) (Δ : ℝ) (x : ℝ × ℕ) :
    wave Δ z (conj z) x = ↑(physicalMode Δ z x) := by
  have hc (m : ℝ) :
      exp (exponent Δ x.1 (-m) z (conj z)) = conj (exp (exponent Δ x.1 m z (conj z))) := by
    rw [← exp_conj]
    simp only [exponent, h.phi_conj, map_mul, map_add, map_sub, conj_conj, conj_ofReal,
      sub_neg_eq_add, ← sub_eq_add_neg]
    ring_nf
  rw [wave, average_conj _ _ hc, physicalMode, ← angular_mul]
  apply congrArg Complex.ofReal
  apply congrArg (angular x.2)
  funext m
  rw [exp_re, exponent, h.phi_conj]
  simp only [add_re, sub_re, mul_re, ofReal_re, ofReal_im, add_im, sub_im, mul_im, conj_re,
    conj_im, zero_mul, sub_zero, add_zero, phi, div_ofNat_re, div_ofNat_im, log_re, log_im]
  congr 2 <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Branch
