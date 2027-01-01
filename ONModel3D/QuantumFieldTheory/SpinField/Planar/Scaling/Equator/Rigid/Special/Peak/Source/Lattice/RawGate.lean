module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Raw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the logarithmic cap the squared chord has a lower bound
in terms of the inner radius alone. No upper cutoff radius is
needed for this estimate. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set Motion
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one)
open Critical

variable {s t n u : ℝ} {x y : Point 2}

theorem cap_bound (hs : 0 < s) (hx : outer t s n x u ≠ 0) : D s x ≤ exp n := by
  have ha : Cap.window n (atPoint s x) ≠ 0 := left_ne_zero_of_mul hx
  have hb := right_ne_zero_of_mul (show Cap.gate n _ * Cap.gate n _ ≠ 0 from ha)
  rw [Cap.opposite_origin,quadratic_atPoint hs.le,← D] at hb
  have he := lt_of_not_ge (fun he => hb (Cap.gate_zero he))
  rw [exp_neg,inv_lt_inv₀ (exp_pos _) (D_pos hs.le x)] at he
  exact he.le

theorem length_product (hs : 0 < s) (hu : u ∈ Icc (0:ℝ) 1) (t : ℝ) (x y : Point 2) :
    exp (lengthLog t s x u 0) * exp (lengthLog t s x u y) ≤
      2 * (exp t * D s x)^2 + s*radius y^2 * D s x / 2 := by
  let k := exp t * U s x u
  have hq := Q_nonneg hs.le x
  have hk : 0 < k := mul_pos (exp_pos _) (U_pos hs.le x u)
  have hd : k * (1 + u^2*Q s x) = exp t * D s x := by
    unfold k U
    rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have he := quadratic_nonneg (k⁻¹ • y - u • x)
  rw [quadratic_sub] at he
  have hp : quadratic (k⁻¹ • y + u • x) ≤ 2*quadratic (k⁻¹ • y) + 2*quadratic (u • x) := by
    rw [quadratic_add]
    linarith only [he]
  rw [quadratic_smul,quadratic_smul] at hp
  have h₁ : exp (lengthLog t s x u y) ≤
      2 * (exp t * D s x) + s*radius y^2/(2*k) := by
    rw [lengthLog,exp_add,exp_log (D_pos hs.le _),exp_add,exp_log (U_pos hs.le x u)]
    change k * (1 + s * quadratic (k⁻¹ • y + u • x)) ≤ _
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hp hs.le)) hk.le).trans ?_
    rw [← hd,Q,show quadratic y = radius y ^ 2 / 4 from rfl]
    field_simp
    nlinarith only [sq_nonneg k]
  have h₂ : 1+u^2*Q s x ≤ D s x := by
    exact add_le_add le_rfl (mul_le_of_le_one_left hq (pow_le_one₀ hu.1 hu.2))
  rw [exp_length_zero t hs,exp_shiftTime t hs.le]
  refine (mul_le_mul_of_nonneg_left h₁ (mul_pos (exp_pos _) (D_pos hs.le x)).le).trans ?_
  rw [mul_add,show exp t*D s x * (2*(exp t*D s x)) = 2*(exp t*D s x)^2 by ring]
  refine add_le_add le_rfl ?_
  rw [← hd,show k*(1+u^2*Q s x) * (s*radius y^2/(2*k)) =
    s*radius y^2*(1+u^2*Q s x)/2 by field_simp]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
