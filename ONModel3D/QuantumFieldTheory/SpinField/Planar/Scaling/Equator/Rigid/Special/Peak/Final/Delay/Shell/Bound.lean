module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Shell.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Separation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Express both the exterior and the screened estimates with
a common power of the separation radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Shell

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut cut_one)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window quadratic_lower scalePrice)
open Source.Motion (D Q D_pos Q_nonneg quadratic_norm)
open Source (quadratic quadratic_nonneg)
open scoped Topology

variable {x y : Point 2} {F : Frame} {w : Window} {n : ℕ}
    {σ L m M a b v d q l K H C r B : ℝ}

def bound (C r B : ℝ) (n : ℕ) := max (B * (16*r)^n) (C * 16^n)

theorem small (hB : 0 ≤ B) (hL : 0 < L) (hr : L/16 ≤ r) (C : ℝ) (n : ℕ) :
    B ≤ bound C r B n / L^n := by
  rw [le_div_iff₀ (pow_pos hL _)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le (by linarith : L ≤ 16*r) _) hB).trans
    (le_max_left ..)

theorem large (hC : 0 ≤ C) (hL : 1 ≤ L/16) (r B : ℝ) (n : ℕ) :
    C / (L/16)^(n+10) ≤ bound C r B n / L^n := by
  have h₀ : 0 < L := by linarith
  refine (div_le_div_of_nonneg_left hC (by positivity)
    (pow_le_pow_right₀ hL (by omega : n ≤ n+10))).trans ?_
  rw [div_pow,div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_max_right ..) (pow_nonneg h₀.le _)

theorem bound_nonneg (hC : 0 ≤ C) (r B : ℝ) (n : ℕ) : 0 ≤ bound C r B n :=
  (mul_nonneg hC (by positivity : 0 ≤ (16:ℝ)^n)).trans (le_max_right ..)

theorem raise {f : Point 2 → ℝ} {z : Site}
    (h : F.Pairing f z d d B) (hB : B ≤ C) : F.Pairing f z d d C :=
  ⟨h.free,h.smooth,h.compact,h.nonneg,fun hx hy =>
    (h.cov hx hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB hx.nonneg) hy.nonneg)⟩

theorem finish (hσ : σ ∈ Ioc (0:ℝ) 1) (hv : v ≤ log (D σ x))
    (hL : 0 < L) (ha : 0 ≤ a) (hB : 0 ≤ B) (hC : 128*B ≤ C) :
    B/L^n*a*(1+σ)*exp (v/32)*(1+σ*Source.quadratic x)^(-(9/4:ℝ)) ≤
      C*a*L^(-(n:ℝ))*σ^(-(100:ℝ))*(1+‖x‖)^(-(4:ℝ)) := by
  have h₁ := hσ.1
  rw [rpow_neg hL.le,rpow_natCast]
  calc
    _ = B/L^n*a*(1+σ)*(exp (v/32)*(1+σ*Source.quadratic x)^(-(9/4:ℝ))) := by ring
    _ ≤ B/L^n*a*(1+σ)*(64*σ^(-(100:ℝ))*(1+‖x‖)^(-(4:ℝ))) := mul_le_mul_of_nonneg_left (decay hσ hv) (by positivity)
    _ = ((1+σ)*64*B)*a*(L^n)⁻¹*σ^(-(100:ℝ))*(1+‖x‖)^(-(4:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (by linarith only [hσ.2] : (1+σ)*64 ≤ 128) hB).trans hC)
        ha) (by positivity)) (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Shell
end
