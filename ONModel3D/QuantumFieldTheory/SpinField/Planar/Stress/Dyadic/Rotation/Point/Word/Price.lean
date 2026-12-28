module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Angular.Bound

/-! # The price of a normalized insertion, including the angular weight -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular

open Filter Set
open scoped Topology

open QFTInfra.Foundation
open Grid (Law)
open Shear (projection Gap Regular gamma)
open Real (exp)
open scoped InnerProductSpace ComplexConjugate CStarAlgebra

variable {ν : Law} {R A B N γ η b : ℝ} {t j k : Fin 3} {n : ℕ}

open Real (log)

theorem wide_leg (hN : 2000 ≤ N) (hA : 0 < A) (ha : A ≤ N)
    (hη : 0 < η) (hu : η ≤ 1) (b : ℝ) :
    η^2 * Cone.leg A (gamma N/2) (η/2) b ≤ exp (241*N + 3*|b|/2) := by
  have hn : 0 < N := hA.trans_le ha
  have hγ : 0 < gamma N := by unfold gamma; positivity
  unfold Cone.leg
  rw [← Real.log_le_iff_le_exp (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), gamma, Real.log_inv, Real.log_pow]
  push_cast
  linarith only [hN, Real.log_le_sub_one_of_pos hn, Real.log_le_sub_one_of_pos hA,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<64),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2), Real.log_nonpos hη.le hu, ha]

theorem leg_weight (hN : 2000 ≤ N) (hA : 0 < A) (ha : A ≤ N)
    (hη : 0 < η) (hu : η ≤ 1) (b : ℝ) :
    η^16 * Cone.leg A (gamma N/2) (η/2) b ≤ exp (241*N + 3*|b|/2) := by
  have hn := hA.trans_le ha
  have hx : 0 < gamma N := by unfold gamma; positivity
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hη.le hu (by decide : 2 ≤ 16))
    (by unfold Cone.leg; positivity)).trans (wide_leg hN hA ha hη hu b)

theorem leg_power (hN : 2000 ≤ N) (hA : 0 < A) (ha : A ≤ N)
    (hη : 0 < η) (hu : η ≤ 1) (b : ℝ) (n : ℕ) :
    η^(16*n) * Cone.leg A (gamma N/2) (η/2) b ^ n ≤
      exp ((n:ℝ) * (241*N + 3*|b|/2)) := by
  have hn := hA.trans_le ha
  have hx : 0 < gamma N := by unfold gamma; positivity
  rw [pow_mul, ← mul_pow, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by unfold Cone.leg; positivity) (leg_weight hN hA ha hη hu b) n

theorem leg_disk (hN : 2000 ≤ N) (hA : 0 < A) (ha : A ≤ N)
    (hη : 0 < η) (hu : η ≤ 1) (hb : |b| ≤ 4*N^16) (hn : (n:ℝ) ≤ 2*N) :
    η^(16*n) * Cone.leg A (gamma N/2) (η/2) b ^ n ≤ exp (1000*N^17) := by
  have hp := hA.trans_le ha
  have h : 1 ≤ N := by linarith only [hN]
  refine (leg_power hN hA ha hη hu b n).trans (Real.exp_le_exp.mpr ?_)
  refine (mul_le_mul hn (show 241*N + 3*|b|/2 ≤ 247*N^16 by
    linarith only [hb, pow_le_pow_right₀ h (by decide : 1 ≤ 16)]) (by positivity) (by positivity)).trans ?_
  linarith only [show 0 ≤ N^17 by positivity]

theorem leg_curve (hN : 2000 ≤ N) (hA : 0 < A) (ha : A ≤ N) (hn : (n:ℝ) ≤ 2*N) :
    Cone.leg A (gamma N/2) (exp (-(2*N^6))/2) 0 ^ n ≤ exp (1000*N^17) := by
  have hp := hA.trans_le ha
  have h : 1 ≤ N := by linarith only [hN]
  have hl := leg_power hN hA ha (Real.exp_pos (-(2*N^6)))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) 0 n
  refine (le_of_mul_le_mul_left (hl.trans ?_)
    (by positivity : 0 < exp (-(2*N^6))^(16*n)))
  rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp, abs_zero]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ N^6 by positivity),
    mul_le_mul_of_nonneg_right hn hp.le, pow_le_pow_right₀ h (by decide : 7 ≤ 17),
    pow_le_pow_right₀ h (by decide : 2 ≤ 17), show 0 ≤ N^17 by positivity]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
