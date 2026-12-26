module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Result.Basic
import Mathlib.Tactic.FinCases

/-! The three positive labels are the origin, the tip and the mark.
Only the remote negative label carries a normalization. Both other
negative labels read the same unscaled local covariance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak

open QFTInfra.Foundation
open Collision.Ring (factor factor_pos)
open Pole (tip tip_norm remote le_remote)
open List (replicate)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ R : ℝ}
    {x y : Point 2}

theorem ne_remote (hr : 10 ≤ R) (hx : ‖x‖ ≤ 2) : x ≠ remote R := by
  rintro rfl
  linarith only [hr, hx, le_remote R]

theorem remote_power (hl : 1/2 < Δ) (hu : Δ ≤ 3/4) (hr : 10 ≤ R) (hx : ‖x‖ ≤ 2) :
    powerKernel Δ x (remote R) ≤ 16 * factor Δ R := by
  have hp : 0 < R := by linarith only [hr]
  have hd : R/2 ≤ dist x (remote R) := by
    have ht := dist_triangle 0 x (remote R)
    rw [dist_zero_left,dist_zero_left] at ht
    linarith only [hr,hx,le_remote R,ht]
  have hm : ‖remote R‖ ≤ 1/2 + R := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, tip_norm, Pole.axis_norm, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hp, abs_of_pos (by norm_num : (0:ℝ) < 1/2), mul_one, mul_one]
  exact (Gap.kernel_bounds hl hu hp ⟨hd,
    (dist_le_norm_add_norm _ _).trans (by linarith only [hr,hx,hm])⟩).2

private theorem label_norm (hx : ‖x‖ ≤ 2) (i : Fin 3) : ‖![0,tip,x] i‖ ≤ 2 := by
  fin_cases i <;> simp [tip_norm, hx]

private theorem label_ne (hy : 0 < y 0) (hy' : y 0 < 1) (hne : x ≠ y) (i : Fin 3) :
    ![0,tip,x] i ≠ y := by
  fin_cases i
  · exact fun he => hy.ne (congrFun he 0)
  · exact fun he => hy'.ne' (Pole.tip_apply.symm.trans (congrFun he 0))
  · exact hne

theorem table_result (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hr : 10 ≤ R) (hx : ‖x‖ ≤ 2) (hy : 0 < y 0) (hy' : y 0 < 1) (hne : x ≠ y) :
    Stable.Result (table ν z Δ R x y) :=
  Pole.ranked_result h hg ![0,tip,x] 0 zero_le_one (by linarith only [hr])
    (fun i => ne_remote hr (label_norm hx i)) (label_ne hy hy' hne)

private theorem local_of_ne (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (R : ℝ) (hy : 0 < y 0) (hy' : y 0 < 1) (hne : x ≠ y)
    (i j : Fin 3) (hj : j ≠ 0) :
    (table ν z Δ R x y [i] [j]).re = powerKernel Δ (![0,tip,x] i) y := by
  simpa only [table, List.replicate_zero, List.map_cons, List.map_nil, one_mul, pow_zero,
    div_one, Complex.ofReal_re, Cloud.joint_pair h hg hu (label_ne hy hy' hne i)] using
    congrArg Complex.re (Pole.ranked_local ν z Δ R 1 ![0,tip,x] 0 y [i] 0 hj)

theorem table_local (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (_hr : 10 ≤ R) (_hx : ‖x‖ ≤ 2)
    (hy : 0 < y 0) (hy' : y 0 < 1) (hne : x ≠ y) (i : Fin 3) :
    (table ν z Δ R x y [i] [1]).re = powerKernel Δ (![0,tip,x] i) y :=
  local_of_ne h hg hu R hy hy' hne i 1 (by decide)

theorem table_pair (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hr : 10 ≤ R) (hx : ‖x‖ ≤ 2)
    (hy : 0 < y 0) (hy' : y 0 < 1) (hne : x ≠ y) (i j : Fin 3) :
    (table ν z Δ R x y [i] [j]).re ≤
      16 + powerKernel Δ 0 y + powerKernel Δ tip y + powerKernel Δ x y := by
  have h₀ : 0 < powerKernel Δ 0 y := powerKernel_pos Δ (label_ne hy hy' hne 0)
  have h₁ : 0 < powerKernel Δ tip y := powerKernel_pos Δ (label_ne hy hy' hne 1)
  have h₂ := powerKernel_pos Δ hne
  by_cases hj : j = 0
  · subst j
    have hi := label_norm hx i
    have he := congrArg Complex.re (Pole.ranked_remote ν z Δ R 1 ![0,tip,x] 0 y [i] 1)
    simp only [Complex.ofReal_re, List.map_cons, List.map_nil, List.replicate_one,
      Cloud.joint_pair h hg hu (ne_remote hr hi), pow_one] at he
    refine he.trans_le ((div_le_iff₀ (factor_pos Δ (by linarith only [hr] : 0 < R))).mpr ?_)
    exact (remote_power h.lower h.upper hr hi).trans
      (mul_le_mul_of_nonneg_right (by linarith only [h₀,h₁,h₂])
        (factor_pos Δ (by linarith only [hr])).le)
  rw [local_of_ne h hg hu R hy hy' hne i j hj]
  fin_cases i <;> simp <;> linarith only [h₀,h₁,h₂]

theorem table_mark (ν : State) (z : UnitFn) (Δ R : ℝ) (d : ℕ) (x y : Point 2) (i : ℕ) :
    Top.marked (table ν z Δ R x y) (1 :: replicate d 0) 0 1 2 d i = mark ν z Δ R d x y i := by
  rw [Top.marked, table, Pole.ranked_local _ _ _ _ _ _ _ _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Complex.ofReal_re]
  simp [mark, allocation]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak
