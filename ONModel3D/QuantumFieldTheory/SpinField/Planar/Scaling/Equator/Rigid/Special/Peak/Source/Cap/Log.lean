module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Lipschitz
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Logarithms at both poles have a half-order modulus in chordal
distance. The costs of the two endpoints occur separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

private theorem log_difference {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x - log y ≤ 2 * √|x - y| * √(y⁻¹) := by
  have hs : √x - √y ≤ √|x - y| := by
    rw [sub_le_iff_le_add, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith only [le_abs_self (x - y), Real.sq_sqrt (abs_nonneg (x-y)),
      Real.sq_sqrt hy.le, mul_nonneg (Real.sqrt_nonneg |x-y|) (Real.sqrt_nonneg y)]
  have hl := log_le_sub_one_of_pos (div_pos (sqrt_pos.mpr hx) (sqrt_pos.mpr hy))
  rw [log_div (by positivity) (by positivity), log_sqrt hx.le, log_sqrt hy.le] at hl
  have he : √x / √y - 1 ≤ √|x - y| * √(y⁻¹) := by
    rw [Real.sqrt_inv, ← div_eq_mul_inv]
    field_simp
    exact hs
  linarith only [hl, he]

theorem log_gap {x y u v w : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : x ≤ u) (hv : y ≤ v)
    (hh : |u - v| ≤ w) :
    |log u - log v| ≤ 2 * √w * (√(x⁻¹) + √(y⁻¹)) := by
  have ha : 0 < u := hx.trans_le hu
  have hb : 0 < v := hy.trans_le hv
  have hm := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) zero_le_two
  apply abs_sub_le_iff.mpr
  refine ⟨(log_difference ha hb).trans ?_, (log_difference hb ha).trans ?_⟩
  · exact mul_le_mul hm ((Real.sqrt_le_sqrt (inv_anti₀ hy hv)).trans
      (le_add_of_nonneg_left (Real.sqrt_nonneg _))) (by positivity) (by positivity)
  · rw [abs_sub_comm v u]
    exact mul_le_mul hm ((Real.sqrt_le_sqrt (inv_anti₀ hx hu)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))) (by positivity) (by positivity)

def swing (d : ℝ) := √(√d)

theorem swing_nonneg (d : ℝ) : 0 ≤ swing d := Real.sqrt_nonneg _

variable {ρ : ℝ} {p x y : Point 2}

theorem chord_quarter (hx : chord p x < 4) (hy : chord p y < 4) :
    |chord p x / 4 - chord p y / 4| ≤ √(chord x y) := by
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith only [chord_lipschitz hx hy, Real.sqrt_nonneg (chord x y)]

private theorem smooth_argument (hρ : 0 ≤ ρ) (p x : Point 2) :
    1 - chord p x / 4 ≤ 1 - chord p x / (4 * (1 + ρ)) :=
  sub_le_sub_left (div_le_div_of_nonneg_left (chord_mem _ _).1
    (by norm_num) (by linarith only [hρ])) _

theorem log_modulus (hρ : 0 ≤ ρ) (hx : chord p x < 4) (hy : chord p y < 4) :
    |chordLog ρ p x - chordLog ρ p y| ≤ 2 * swing (chord x y) *
      (√(oppositeCost (chord p x)) + √(oppositeCost (chord p y))) := by
  refine log_gap (by linarith only [hx]) (by linarith only [hy])
    (smooth_argument hρ p x) (smooth_argument hρ p y) ?_
  rw [sub_sub_sub_cancel_left, ← sub_div, abs_div,
    abs_of_pos (by positivity : 0 < 4 * (1 + ρ))]
  have h := chord_quarter hx hy
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
  rw [abs_sub_comm]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
    (by linarith only [hρ])).trans h

theorem log_size (hρ : 0 ≤ ρ) (hx : chord p x < 4) :
    |chordLog ρ p x| ≤ 2 * √(oppositeCost (chord p x)) := by
  have hp : 0 < 1 - chord p x / 4 := by linarith only [hx]
  have hl := smooth_argument hρ p x
  have hu := sub_le_self (1 : ℝ) (div_nonneg (chord_mem p x).1
    (by positivity : (0 : ℝ) ≤ 4 * (1 + ρ)))
  rw [chordLog, abs_of_nonpos (log_nonpos (hp.le.trans hl) hu), oppositeCost]
  have hh := log_le_sub_one_of_pos (sqrt_pos.mpr (inv_pos.mpr hp))
  rw [log_sqrt (inv_nonneg.mpr hp.le), log_inv] at hh
  linarith only [hh, log_le_log hp hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
