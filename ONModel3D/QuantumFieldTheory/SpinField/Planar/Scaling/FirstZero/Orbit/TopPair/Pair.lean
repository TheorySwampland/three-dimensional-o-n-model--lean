module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Pair
import Mathlib.Tactic.FinCases

/-! The remote column is normalized by the power kernel at its radius.
The other two columns use the actual covariance with the local point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair

open Collision QFTInfra.Foundation
open Return (Tail)
open Collision.Ring (factor_pos)
open Peak (ne_remote remote_power allocation)
open Pole (tip)
open List (replicate)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ R : ℝ}
    {U : Tail} {x y : Point 2}

theorem table_result (U : Tail) (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hr : 10 ≤ R) (hx : ‖x‖ ≤ 2) (hy : 0 < y 0) (hy' : y 0 < 1) (hne : x ≠ y) :
    Stable.Result (table U ν z Δ R x y) :=
  Leg.ranked_result U h hg ![0,tip,x] 0 zero_le_one (by linarith only [hr])
    (fun i => ne_remote hr (Peak.label_norm hx i)) (Peak.label_ne hy hy' hne)

private theorem local_of_ne (h : Sample ν S z μ Δ U) (R : ℝ) (hy : 0 < y 0) (hy' : y 0 < 1) (hne : x ≠ y)
    (i j : Fin 3) (hj : j ≠ 0) :
    (table U ν z Δ R x y [i] [j]).re = powerKernel Δ (![0,tip,x] i) y := by
  simpa only [table, List.replicate_zero, List.map_cons, List.map_nil, one_mul, pow_zero,
    div_one, Complex.ofReal_re, joint_pair h (Peak.label_ne hy hy' hne i)] using
    congrArg Complex.re (Leg.ranked_local U ν z Δ R 1 ![0,tip,x] 0 y [i] 0 hj)

theorem table_local (h : Sample ν S z μ Δ U) (_hr : 10 ≤ R) (_hx : ‖x‖ ≤ 2)
    (hy : 0 < y 0) (hy' : y 0 < 1) (hne : x ≠ y) (i : Fin 3) :
    (table U ν z Δ R x y [i] [1]).re = powerKernel Δ (![0,tip,x] i) y :=
  local_of_ne h R hy hy' hne i 1 (by decide)

theorem table_pair (h : Sample ν S z μ Δ U) (hr : 10 ≤ R) (hx : ‖x‖ ≤ 2)
    (hy : 0 < y 0) (hy' : y 0 < 1) (hne : x ≠ y) (i j : Fin 3) :
    (table U ν z Δ R x y [i] [j]).re ≤
      16 + powerKernel Δ 0 y + powerKernel Δ tip y + powerKernel Δ x y := by
  have h₀ : 0 < powerKernel Δ 0 y := powerKernel_pos Δ (Peak.label_ne hy hy' hne 0)
  have h₁ : 0 < powerKernel Δ tip y := powerKernel_pos Δ (Peak.label_ne hy hy' hne 1)
  have h₂ := powerKernel_pos Δ hne
  by_cases hj : j = 0
  · subst j
    have hi := Peak.label_norm hx i
    have he := congrArg Complex.re (Leg.ranked_remote U ν z Δ R 1 ![0,tip,x] 0 y [i] 1)
    simp only [Complex.ofReal_re, List.map_cons, List.map_nil, List.replicate_one,
      joint_pair h (ne_remote hr hi), pow_one] at he
    refine he.trans_le ((div_le_iff₀ (factor_pos Δ (by linarith only [hr] : 0 < R))).mpr ?_)
    exact (remote_power h.lower h.upper hr hi).trans
      (mul_le_mul_of_nonneg_right (by linarith only [h₀,h₁,h₂])
        (factor_pos Δ (by linarith only [hr])).le)
  rw [local_of_ne h R hy hy' hne i j hj]
  fin_cases i <;> simp <;> linarith only [h₀,h₁,h₂]

theorem table_mark (U : Tail) (ν : State) (z : UnitFn) (Δ R : ℝ) (d : ℕ) (x y : Point 2) (i : ℕ) :
    Top.marked (table U ν z Δ R x y) (1 :: replicate d 0) 0 1 2 d i = mark U ν z Δ R d x y i := by
  rw [Top.marked, table, Leg.ranked_local U _ _ _ _ _ _ _ _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Complex.ofReal_re]
  simp [mark, allocation]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair
