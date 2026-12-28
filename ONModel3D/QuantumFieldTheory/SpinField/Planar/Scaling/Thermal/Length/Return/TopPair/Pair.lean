module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.TopPair.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Result.Basic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Pair
import Mathlib.Tactic.FinCases

/-! The remote column is normalized by the radial reading at its radius.
The other two columns use the actual covariance with the local point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.TopPair

open Collision QFTInfra.Foundation
open FirstZero.Return (Tail)
open Peak (ne_remote allocation)
open Pole (tip)
open List (replicate)

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {R : ℝ} {U : Tail} {x y : Point 2}

theorem table_result_at (U : Tail) (h : SeparatedBound ν z U) (Γ : Ring.Gauge)
    (hr : 10 ≤ R) (hx : ‖x‖ ≤ 2) (hy : 0 < y 0) (hy' : y 0 < 1) (hne : x ≠ y) :
    Stable.Result (tableAt U ν z Γ R x y) := by
    let X : Fin 3 → Point 2 := ![0,tip,x]
    let Y : Fin 3 → Point 2 := fun i => if i = 0 then Pole.remote R else y
    have he (i j : Fin 3) : X i ≠ Y j := by
      unfold Y
      split
      · exact ne_remote hr (Peak.label_norm hx i)
      · exact Peak.label_ne hy hy' hne i
    refine (joint_result_sep U h X Y he).scale _ _ (fun _ => zero_le_one) ?_
    intro j
    change 0 ≤ if j = 0 then (Γ.radial R)⁻¹ else (1:ℝ)
    split
    · exact (inv_pos.mpr (Γ.positive (by linarith only [hr]))).le
    · exact zero_le_one

private theorem local_of_ne_at (h : SampleAt ν S z μ Γ U) (R : ℝ)
    (hy : 0 < y 0) (hy' : y 0 < 1) (hne : x ≠ y) (i j : Fin 3) (hj : j ≠ 0) :
    (tableAt U ν z Γ R x y [i] [j]).re = Γ.kernel (![0,tip,x] i) y := by
  simpa only [tableAt, List.replicate_zero, List.map_cons, List.map_nil, one_mul, pow_zero,
    div_one, Complex.ofReal_re, h.joint_pair (Peak.label_ne hy hy' hne i)] using
    congrArg Complex.re (Leg.ranked_local_at U ν z Γ R 1 ![0,tip,x] 0 y [i] 0 hj)

theorem table_local_at (h : SampleAt ν S z μ Γ U) (_hr : 10 ≤ R) (_hx : ‖x‖ ≤ 2)
    (hy : 0 < y 0) (hy' : y 0 < 1) (hne : x ≠ y) (i : Fin 3) :
    (tableAt U ν z Γ R x y [i] [1]).re = Γ.kernel (![0,tip,x] i) y :=
  local_of_ne_at h R hy hy' hne i 1 (by decide)

theorem table_pair_at (h : SampleAt ν S z μ Γ U) (hr : 10 ≤ R) (hb : RemoteBound Γ R)
    (hx : ‖x‖ ≤ 2) (hy : 0 < y 0) (hy' : y 0 < 1) (hne : x ≠ y) (i j : Fin 3) :
    (tableAt U ν z Γ R x y [i] [j]).re ≤
      16 + Γ.kernel 0 y + Γ.kernel tip y + Γ.kernel x y := by
  have h₀ : 0 < Γ.kernel 0 y := Ring.Control.kernel_pos Γ (Peak.label_ne hy hy' hne 0)
  have h₁ : 0 < Γ.kernel tip y := Ring.Control.kernel_pos Γ (Peak.label_ne hy hy' hne 1)
  have h₂ := Ring.Control.kernel_pos Γ hne
  by_cases hj : j = 0
  · subst j
    have hi := Peak.label_norm hx i
    have he := congrArg Complex.re (Leg.ranked_remote_at U ν z Γ R 1 ![0,tip,x] 0 y [i] 1)
    simp only [Complex.ofReal_re, List.map_cons, List.map_nil, List.replicate_one,
      h.joint_pair (ne_remote hr hi), pow_one] at he
    have hp := Γ.positive (by linarith only [hr] : 0 < R)
    refine he.trans_le ((div_le_iff₀ hp).mpr ?_)
    exact (hb hi).trans
      (mul_le_mul_of_nonneg_right (by linarith only [h₀,h₁,h₂]) hp.le)
  rw [local_of_ne_at h R hy hy' hne i j hj]
  fin_cases i <;> simp <;> linarith only [h₀,h₁,h₂]

theorem table_mark_at (U : Tail) (ν : Path) (z : UnitFn) (Γ : Ring.Gauge) (R : ℝ)
    (d : ℕ) (x y : Point 2) (i : ℕ) :
    Top.marked (tableAt U ν z Γ R x y) (1 :: replicate d 0) 0 1 2 d i = markAt U ν z Γ R d x y i := by
  rw [Top.marked, tableAt, Leg.ranked_local_at U _ _ _ _ _ _ _ _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Complex.ofReal_re]
  simp [markAt, allocation]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.TopPair
