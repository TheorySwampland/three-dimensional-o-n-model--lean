module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Potential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Actual
import Mathlib.Tactic.Linarith

/-! # Regularity of the translated potential

Every marked velocity has the same physical horizon bound. The mesh
estimates use this bound at the moment a coordinate enters the flux. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Finset QFTInfra.Foundation
open Selection.Observation.Estimate
open Discrete.Cover Discrete.Cover.Interpolation
open Ward.Stream (physical soft)
open Ward.Blur (triple_eq)

variable {n m H M r : ℕ} {x : Fin n → Site} {v : Fin n → Point 2} {a b : Spacing} {u h : ℝ}

private theorem atom_input {z : Site} {c : Point 2} (hh : H+2 ≤ M)
    (hc : ‖c‖ ≤ b.val * M) (i j : Fin 3) :
    Input b M 1 (atom H z c i j) := by
  have hi : |c i| ≤ b.val * M := (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm c i).trans hc)
  constructor
  · intro y
    have he := (Contact.flux_abs (by omega : 0 < H+2) j (y-z)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hh) zero_le_two)
    rw [atom,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    refine (mul_le_mul (div_le_div_of_nonneg_right hi (by norm_num)) he
      (abs_nonneg _) (div_nonneg (mul_nonneg b.property.le (Nat.cast_nonneg _)) (by norm_num))).trans ?_
    linarith only [mul_nonneg b.property.le (sq_nonneg (M:ℝ))]
  intro y d hd
  have he : ‖(y+d-z)-(y-z)‖ ≤ 1 := by
    rw [sub_sub_sub_cancel_right,add_sub_cancel_left]
    simpa only [Nat.cast_one] using mem_box_norm.mp hd
  rw [atom,atom,← mul_sub,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact (mul_le_mul (div_le_div_of_nonneg_right hi (by norm_num)) (flux_step _ _ he)
    (abs_nonneg _) (div_nonneg (mul_nonneg b.property.le (Nat.cast_nonneg _)) (by norm_num))).trans_eq (by ring)

private theorem tensor_input (p : Layout m H M x) (hv : ∀ i, ‖v i‖ ≤ b.val * M) (i j : Fin 3) :
    Input b M (n+3) (tensor H x v i j) := by
  have hh : H+2 ≤ M := by have := p.wide; have := p.outer; omega
  exact (Input.sum (F := fun k => atom H (x k) (v k) i j) (fun k =>
    atom_input hh (hv k) i j)).mono (le_add_of_nonneg_right (by norm_num))

private theorem tensor_outer (b : Spacing) (v : Fin n → Point 2) (p : Layout m H M x)
    (hr : 3*r ≤ m) (i j : Fin 3) :
    ∀ y ∉ box (3*M/4), physical b (soft r (tensor H x v)) i j y = 0 := by
  intro y hy
  rw [physical]
  refine mul_eq_zero_of_right _ (triple_eq hr fun w hw => ?_)
  rw [tensor]
  refine sum_eq_zero fun k _ => ?_
  rw [atom,Contact.flux,Contact.cut_zero (by omega : 0 < H+2)
    (outside p p.outer (p.center k) hy hw),zero_mul,mul_zero]

theorem tensor_regular (t : Sizes a u h m) (p : Layout m H (horizon a u) x)
    (hr : 3*r ≤ m) (hl : u^3/4 < a.val*r) (hab : a.val ≤ b.val) (hba : b.val ≤ 2*a.val)
    (hv : ∀ i, ‖v i‖ ≤ b.val * horizon a u) (i j : Fin 3) :
    let F := physical b (soft r (tensor H x v))
    Ward.Cubic.Regular b (charge n * u^(-13:ℝ)) 4 (F i j) ∧
      ∀ y ∉ box (3*horizon a u/4), F i j y = 0 :=
  ⟨Input.charge t hab hba hl (tensor_input p hv i j),tensor_outer b v p hr i j⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
