module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Approach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Inside the comparison disk the second moment of the vacuum is already controlled by the contact envelope. The extra second moment of the spherical correction is paid from the scale reserve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Stress.Geometry (radius_pos)
open Motion (LengthPair unitField)
open scoped Topology
open scoped Classical

variable {d η U B M L R T : ℝ} {x : Point 2} {P : LengthPair} {N : ℕ}
    {W F : Point 2 → ℝ}

theorem vacuum_moment (hη : η ≤ 1) (hx : x ≠ 0) (U : ℝ) :
    quadratic x * |vacuum U x| ≤ U^2 * shape η (radius x) := by
  have hp := radius_pos hx
  have he : (radius x ^ 4)⁻¹ ≤ shape η (radius x) := by
    rcases le_total (radius x) 1 with h|h
    · rw [shape_small hη ⟨hp,h⟩,← rpow_ofNat,← rpow_neg hp.le]
      exact rpow_le_rpow_of_exponent_ge hp h (by linarith only [hη])
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ h)).trans (shape_ge ..)
  rw [quadratic,vacuum,abs_of_nonneg (by positivity : 0 ≤ U^2/radius x^6)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg U))
  field_simp
  nlinarith only [sq_nonneg U]

theorem inside_moment (hη : η ≤ 1) (hR : 1 ≤ R)
    (hx : x ≠ 0) (hr : radius x ≤ R)
    (hf : |F x - vacuum U x| ≤ B*shape η (radius x)) :
    quadratic x * |F x| ≤ (B+U^2)*R^2*shape η (radius x) := by
  have hs := shape_ge η (radius x)
  have hm : quadratic x ≤ R^2 := by
    unfold quadratic
    linarith only [pow_le_pow_left₀ (radius_pos hx).le hr 2,sq_nonneg R]
  have he := mul_le_mul hm hf (abs_nonneg _) (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub (F x) (vacuum U x))
    (quadratic_nonneg x)
  linarith only [he,hh,vacuum_moment hη hx U,
    mul_le_mul_of_nonneg_right (one_le_pow₀ hR (n := 2))
      (by positivity : 0 ≤ U^2*shape η (radius x))]

theorem reserve (hR : 1 ≤ R) (hL : R^N ≤ L) (hN : 10 ≤ N) :
    R^2/L^2 ≤ (R^(N+8))⁻¹ := by
  have hl := (one_le_pow₀ hR).trans hL
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact (pow_le_pow_right₀ hR (by omega : 2+(N+8) ≤ N*2)).trans (by rw [pow_mul]; gcongr)

theorem scaled_moment (hη : η ∈ Ioc 0 1) (hB : 1 ≤ B) (hR : 1 ≤ R)
    (hx : x ≠ 0) (hr : radius x ≤ R) (hL : R^N ≤ L) (hN : 10 ≤ N)
    (hf : |F x - vacuum U x| ≤ B*shape η (radius x)) :
    quadratic x * |F x| / L^2 ≤ (B+U^2)*(R^(N+1))⁻¹ * contactWeight (η/2) (radius x) := by
  have hs := shape_ge η (radius x)
  refine (div_le_div_of_nonneg_right (inside_moment hη.2 hR hx hr hf)
    (sq_nonneg L)).trans ?_
  rw [mul_div_right_comm,mul_div_assoc,mul_assoc (B+U^2),mul_assoc (B+U^2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_right (reserve hR hL hN)
    (zero_le_one.trans hs)).trans (scale_weight hη hR ⟨radius_pos hx,hr⟩ N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
