module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Chord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! In the moving band the transverse distance is comparable to the distance to the nearer contact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric Real
open Bow.Fan (Chart Rim Wide Sweep)
open Latitude (widths belt)
open scoped ComplexConjugate

variable {g : Chart} {r b β θ : ℝ}
    {C h U : ℝ} {z : ℂ} {X Y : ℝ → Set ℂ}

open Bow.Fan (reach side direction)
open scoped RealInnerProductSpace



namespace Sites

variable (v : Sites g r)
include v

theorem factors (z : ℂ) :
    g.radius r * reach (g.start r) (g.finish r) z ≤
      dist z (g.start r) * dist z (g.finish r) := by
  have hh := dist_triangle_left (g.start r) (g.finish r) z
  rw [v.opposite] at hh
  unfold reach
  rcases le_total (dist z (g.start r)) (dist z (g.finish r)) with h|h
  · rw [min_eq_left h,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [hh,h]) dist_nonneg
  rw [min_eq_right h]
  exact mul_le_mul_of_nonneg_right (by linarith only [hh,h]) dist_nonneg

theorem large (z : ℂ) :
    g.radius r * reach (g.start r) (g.finish r) z ≤
      |level g r z| + 2*g.radius r*|ordinate g r z| := by
  have hr := v.pos
  refine (v.factors z).trans ?_
  rw [← sq_le_sq₀ (by positivity) (by positivity),v.product,add_sq]
  simp only [mul_pow,sq_abs]
  linarith only [mul_nonneg (show 0 ≤ 2*|level g r z| by positivity)
    (show 0 ≤ 2*g.radius r*|ordinate g r z| by positivity)]

theorem transverse (hC : C*β ≤ 1/100) (hd : dist z (g.center r) ≤ 2)
    (hh : |dist z (g.center r) - g.radius r| ≤ C*β*reach (g.start r) (g.finish r) z) :
    reach (g.start r) (g.finish r) z / 4 ≤ |ordinate g r z| ∧
      |level g r z| ≤ 3*(C*β)*reach (g.start r) (g.finish r) z := by
  let u := reach (g.start r) (g.finish r) z
  have hu : 0 ≤ u := le_min dist_nonneg dist_nonneg
  have hr := v.pos
  have hz : |level g r z| ≤ 3*(C*β)*u := by
    rw [level,sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ dist z (g.center r)+g.radius r by positivity),
      mul_assoc]
    exact mul_le_mul (by linarith only [hd,v.size.2]) hh (abs_nonneg _) (by norm_num)
  refine ⟨?_,hz⟩
  apply le_of_mul_le_mul_left _ (show 0 < 2*g.radius r by positivity)
  linarith only [hu,v.large z,hz,mul_le_mul_of_nonneg_right hC hu,
    mul_le_mul_of_nonneg_right v.size.1 hu]

theorem near (hC : C*β ≤ 1/100)
    (hh : |dist z (g.center r) - g.radius r| ≤ C*β*reach (g.start r) (g.finish r) z) :
    dist z (g.center r) ≤ 2 := by
  let u := reach (g.start r) (g.finish r) z
  have hu : 0 ≤ u := le_min dist_nonneg dist_nonneg
  have ih : u ≤ dist z (g.center r) + g.radius r :=
    (min_le_left _ _).trans ((dist_triangle_right ..).trans_eq (congrArg _ v.start))
  linarith only [(abs_le.mp hh).2,mul_le_mul_of_nonneg_right hC hu,ih,v.size.2]

end Sites

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
