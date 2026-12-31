module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Moment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the magnetic integrand directly to a common function on the plane. The auxiliary function can depend on the comparison radius. Only the actual integrands have to be measurable. -/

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

def normalized (U L : ℝ) (F : Point 2 → ℝ) (x : Point 2) := planePair U L F x / L

theorem flat_bound (hη : η ∈ Ioc 0 1) (hB : 1 ≤ B) (hR : 1 ≤ R)
    (hx : x ≠ 0) (hw : R < radius x → W x = 0)
    (hf : radius x ≤ R → |F x-vacuum U x| ≤ B*shape η (radius x))
    (ha : |F x-W x| ≤ M*contactWeight (η/2) (radius x)) (hm : 0 ≤ M) :
    |flatPair U W x| ≤ (U^2+B*R^6+M)*majorant (η/2) x := by
  have hp := radius_pos hx
  have hc := weight_pos (η/2) hp
  rw [flatPair,abs_mul,abs_of_nonneg (quadratic_nonneg x),majorant,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (quadratic_nonneg x)
  rcases lt_or_ge R (radius x) with h|h
  · rw [hw h,sub_zero,vacuum,contactWeight,ite_eq_right (not_le.mpr (hR.trans_lt h)),
      abs_of_nonneg (by positivity : 0 ≤ U^2/radius x^6),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith only [hm,show 0 ≤ B*R^6 by positivity])
      (by positivity)
  have he := (hf h).trans (mul_le_mul_of_nonneg_left (shape_le hη hR ⟨hp,h⟩) (by positivity))
  rw [abs_sub_comm] at he
  refine (abs_sub_le _ (F x) _).trans ?_
  linarith only [he,ha,mul_nonneg (sq_nonneg U) hc.le]

theorem close_integrand (hη : η ∈ Ioc 0 1) (hB : 1 ≤ B) (hR : 1 ≤ R)
    (hL : R^N ≤ L) (hN : 10 ≤ N) (hx : x ≠ 0)
    (hw : R < radius x → W x = 0)
    (hf : radius x ≤ R → |F x-vacuum U x| ≤ B*shape η (radius x))
    (ha : |F x-W x| ≤ M*(R^(N+1))⁻¹*contactWeight (η/2) (radius x)) :
    |normalized U L F x - flatPair U W x| ≤
      (M+B+U^2)*(R^(N+1))⁻¹*majorant (η/2) x := by
  have hp := zero_lt_one.trans_le ((one_le_pow₀ hR).trans hL)
  have hh := weight_pos (η/2) (radius_pos hx)
  have hi := mul_le_mul_of_nonneg_left ha (quadratic_nonneg x)
  rw [majorant]
  rcases lt_or_ge R (radius x) with h|h
  · have he : normalized U L F x - flatPair U W x =
        -(L^2 * log (1+quadratic x/L^2) * F x) := by
      rw [normalized,planePair,flatPair,hw h,sub_zero]
      field_simp
      ring
    have hq := div_nonneg (quadratic_nonneg x) (sq_nonneg L)
    have hz := log_nonneg (le_add_of_nonneg_right hq)
    have hl := mul_le_mul_of_nonneg_left (sub_nonneg.mp (logRemainder_nonneg hq)
      : log (1+quadratic x/L^2) ≤ quadratic x/L^2) (sq_nonneg L)
    rw [mul_div_cancel₀ _ (pow_pos hp 2).ne'] at hl
    rw [hw h,sub_zero] at hi
    rw [he,abs_neg,abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg L) hz)]
    refine (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans (hi.trans ?_)
    linarith only [show 0 ≤ (B+U^2)*(R^(N+1))⁻¹*quadratic x*contactWeight (η/2) (radius x)
      from mul_nonneg (mul_nonneg (by positivity) (quadratic_nonneg _)) hh.le]
  have he := plane_error U hp F F x
  rw [Real.norm_eq_abs,sub_self,abs_zero,mul_zero,mul_zero,add_zero] at he
  have hu : |normalized U L F x-flatPair U F x| ≤
      quadratic x * (quadratic x * |F x| /L^2) := by
    rw [normalized,div_sub' hp.ne',abs_div,abs_of_pos hp]
    exact (div_le_div_of_nonneg_right he hp.le).trans_eq (by ring)
  have hj : |flatPair U F x - flatPair U W x| = quadratic x*|F x-W x| := by
    rw [flatPair,flatPair,← mul_sub,sub_sub_sub_cancel_left,abs_mul,
      abs_of_nonneg (quadratic_nonneg x),abs_sub_comm]
  refine (abs_sub_le _ (flatPair U F x) _).trans ?_
  rw [hj]
  refine (add_le_add (hu.trans (mul_le_mul_of_nonneg_left
    (scaled_moment hη hB hR hx h hL hN (hf h)) (quadratic_nonneg x))) hi).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
