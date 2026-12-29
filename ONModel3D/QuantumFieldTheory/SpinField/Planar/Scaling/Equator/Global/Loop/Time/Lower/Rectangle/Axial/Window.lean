module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Axial.Newton
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Axial.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.Box
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive heat gap gives a bounded complex interpolant on a fixed
physical window around the origin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Axial

open MeasureTheory Recovery.Plane
open Light.Plane (Whole forward forward_norm)
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}

theorem window (hν : IsFreeBoundaryState betaChi ν) {R d : ℝ} {k : ℕ}
    (hR : 0 < R) (hd : 0 < d) (hk : 10000000 * d * R ≤ (k : ℝ))
    {x y : Whole ν} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    let M := ⌊d * R⌋₊
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z ∈ Crossing.box (-d) d d, ‖f z‖ ≤ 2) ∧
      ∀ j : ℤ, j.natAbs ≤ M →
        f (((j : ℝ) * R⁻¹ : ℝ) : ℂ) =
          inner ℂ x (((Cone.U hν 0 ^ 2) ^ ((M : ℤ) - j).toNat) ((forward hν ^ k) y)) := by
  let M := ⌊d * R⌋₊
  let A := forward hν
  let V := Cone.U hν 0 ^ 2
  let C : ℝ := 131072 / (k : ℝ)
  let g (z : ℂ) := (M : ℂ) - (R : ℂ) * z
  have hdR : 0 < d * R := mul_pos hd hR
  have hM : (M : ℝ) ≤ d * R := Nat.floor_le hdR.le
  have hkpos : 0 < (k : ℝ) := (show 0 < 10000000 * d * R by positivity).trans_le hk
  have hlengthR : 16 * (2 * (M : ℝ)) ≤ (k : ℝ) := by
    nlinarith only [hk, hM, hdR.le]
  have hlength : 16 * (2 * M) ≤ k := by exact_mod_cast hlengthR
  have hC : 0 < C := div_pos (by norm_num) hkpos
  have hA : ‖A ^ k‖ ≤ 1 :=
    (norm_pow_le' A (Nat.cast_pos.mp hkpos)).trans
      (pow_le_one₀ (norm_nonneg A) (forward_norm hν))
  have hg : Differentiable ℂ g :=
    (differentiable_const (M : ℂ)).sub (differentiable_id.const_mul (R : ℂ))
  refine ⟨newton A V x y k (2 * M) ∘ g, (newton_entire A V x y k (2 * M)).comp hg, ?_, ?_⟩
  · intro z hz
    have hzr : |z.re| ≤ d := abs_le.mpr ⟨hz.1, hz.2.1⟩
    have hz0 : ‖z‖ ≤ 2 * d :=
      (Complex.norm_le_abs_re_add_abs_im z).trans ((add_le_add hzr hz.2.2).trans_eq (two_mul d).symm)
    have hgz : ‖g z‖ ≤ 3 * d * R := calc
      _ ≤ ‖(M : ℂ)‖ + ‖(R : ℂ) * z‖ := norm_sub_le _ _
      _ = (M : ℝ) + R * ‖z‖ := by
        rw [Complex.norm_natCast, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
      _ ≤ d * R + R * (2 * d) := add_le_add hM (mul_le_mul_of_nonneg_left hz0 hR.le)
      _ = _ := by ring
    have hsum : ‖g z‖ + ((2 * M : ℕ) : ℝ) ≤ 5 * d * R := by
      push_cast
      linarith only [hgz, hM]
    have hbound : 6 * C * (‖g z‖ + ((2 * M : ℕ) : ℝ)) ≤ 1 := calc
      _ ≤ 6 * C * (5 * d * R) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (3932160 * d * R) / (k : ℝ) := by dsimp only [C]; ring
      _ ≤ 1 := (div_le_one hkpos).mpr (by nlinarith only [hk, hdR.le])
    exact newton_bound A V x y k (2 * M) hC hx hy hA (power_bound hν hlength) hbound
  · intro j hj
    let n := ((M : ℤ) - j).toNat
    have hnonneg : 0 ≤ (M : ℤ) - j := by omega
    have hn : n ≤ 2 * M := by dsimp only [n]; omega
    have hnZ : (n : ℤ) = (M : ℤ) - j := Int.toNat_of_nonneg hnonneg
    have hnC : (n : ℂ) = (M : ℂ) - (j : ℂ) := by exact_mod_cast hnZ
    have hscale : R * ((j : ℝ) * R⁻¹) = (j : ℝ) := by
      rw [mul_left_comm, mul_inv_cancel₀ hR.ne', mul_one]
    have hscaleC : (R : ℂ) * (((j : ℝ) * R⁻¹ : ℝ) : ℂ) = (j : ℂ) := by exact_mod_cast hscale
    change newton A V x y k (2 * M) ((M : ℂ) - (R : ℂ) * (((j : ℝ) * R⁻¹ : ℝ) : ℂ)) =
      inner ℂ x ((V ^ n) ((A ^ k) y))
    rw [hscaleC, ← hnC]
    exact newton_nat A V x y k (2 * M) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Axial
end
