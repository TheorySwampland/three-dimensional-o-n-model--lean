module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Cell
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polar cells for an annular layer. Quantizing the angle in units of
arc length on the outer circle controls the chord at every smaller
radius, including the origin. The count grows linearly in the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Bound.Round

open Finset
open Prior.Square (span mem_span card_span)

variable {r e : ℝ} {z w : ℂ}

/-- Radial displacement and arc length on the outer circle. -/
def cell (r e : ℝ) (z : ℂ) : ℤ × ℤ :=
  (⌊(‖z‖-r)/(e/128)⌋,⌊(r+2*e)*z.arg/(e/128)⌋)

/-- A finite range of labels covering the annular layer. -/
def cells (r e : ℝ) : Finset (ℤ × ℤ) :=
  span (e/128) (-(2*e)) (2*e) ×ˢ span (e/128) (-((r+2*e)*4)) ((r+2*e)*4)

theorem mem_cells (he : 0 < e) (hr : 0 ≤ r) (hz : |‖z‖-r| ≤ 2*e) :
    cell r e z ∈ cells r e := by
  have ha : |(r+2*e)*z.arg| ≤ (r+2*e)*4 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ r+2*e)]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_arg_le_pi z).trans Real.pi_lt_four.le) (by positivity)
  exact mem_product.mpr ⟨mem_span (by positivity) (abs_le.mp hz).1 (abs_le.mp hz).2,
    mem_span (by positivity) (abs_le.mp ha).1 (abs_le.mp ha).2⟩

theorem card_cells (he : 0 < e) (hr : 0 ≤ r) :
    ((cells r e).card : ℝ) ≤ 1028^2 * (1+(2*r)/e) := by
  have h₁ := card_span (s := e/128) (a := -(2*e)) (b := 2*e)
    (by positivity) (by linarith only [he])
  have h₂ := card_span (s := e/128) (a := -((r+2*e)*4)) (b := (r+2*e)*4)
    (by positivity) (by linarith only [he,hr])
  rw [show (2*e - -(2*e))/(e/128)+2 = 514 by field_simp; ring] at h₁
  rw [show ((r+2*e)*4 - -((r+2*e)*4))/(e/128)+2 = 1024*(r/e)+2050 by
    field_simp; ring] at h₂
  rw [cells,card_product,Nat.cast_mul]
  refine (mul_le_mul h₁ h₂ (by positivity) (by norm_num)).trans ?_
  rw [mul_div_assoc]
  linarith only [div_nonneg hr he.le]

private theorem chord (a b : ℝ) :
    ‖Complex.exp (a*Complex.I) - Complex.exp (b*Complex.I)‖ ≤ |a-b| := by
  have h : Complex.exp (a*Complex.I) - Complex.exp (b*Complex.I) =
      (Complex.exp (Complex.I*(↑(a-b) : ℂ))-1)*Complex.exp (b*Complex.I) := by
    rw [sub_mul,one_mul,← Complex.exp_add,Complex.ofReal_sub]
    congr 2
    ring
  rw [h,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)

private theorem polar (z w : ℂ) :
    ‖z-w‖ ≤ ‖z‖*|z.arg-w.arg| + |‖z‖-‖w‖| := by
  let u := Complex.exp (z.arg*Complex.I)
  let v := Complex.exp (w.arg*Complex.I)
  have h : z-w = (‖z‖:ℂ)*(u-v) + (↑(‖z‖-‖w‖) : ℂ)*v := by
    rw [Complex.ofReal_sub,mul_sub,sub_mul,sub_add_sub_cancel]
    exact congrArg₂ (· - ·) (Complex.norm_mul_exp_arg_mul_I z).symm
      (Complex.norm_mul_exp_arg_mul_I w).symm
  rw [h]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z),
    Real.norm_eq_abs,show ‖v‖ = 1 from Complex.norm_exp_ofReal_mul_I _,mul_one]
  exact add_le_add (mul_le_mul_of_nonneg_left (chord _ _) (norm_nonneg z)) le_rfl

theorem near_of_cell (he : 0 < e) (hr : 0 ≤ r) (hz : |‖z‖-r| ≤ 2*e)
    (h : cell r e z = cell r e w) : ‖z-w‖ ≤ 2*(e/128) := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have hp : 0 < e/128 := by positivity
  have hρ := (Int.abs_sub_lt_one_of_floor_eq_floor h₁).le
  have hθ := (Int.abs_sub_lt_one_of_floor_eq_floor h₂).le
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_one hp,sub_sub_sub_cancel_right] at hρ
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_one hp,← mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ r+2*e)] at hθ
  rw [two_mul]
  exact (polar z w).trans (add_le_add ((mul_le_mul_of_nonneg_right
    (by linarith only [(abs_le.mp hz).2] : ‖z‖ ≤ r+2*e) (abs_nonneg _)).trans hθ) hρ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Bound.Round
end
