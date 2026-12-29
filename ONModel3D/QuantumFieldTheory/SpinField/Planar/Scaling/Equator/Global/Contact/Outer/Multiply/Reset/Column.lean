module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Order
import Mathlib.Tactic.Ring

/-! A regularized conditional column has the true ring conditional in its
numerator and loses at most the regularizer times the number of labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset

open Matrix Finset

variable {X U I : Type} [Fintype X] [DecidableEq I]

def ringMass (w : X × U → ℝ) (u : U) := ∑ x, w (x,u)

def conditional (w : X × U → ℝ) (u : U) (x : X) := w (x,u) / ringMass w u

def labelMass (w : X × U → ℝ) (a : X × U → I) (u : U) (i : I) :=
  Clamp.mass (conditional w u) (fun x => a (x,u)) i

def regularColumn (w : X × U → ℝ) (a : X × U → I) (r : ℝ) (u : U) : Matrix X I ℝ :=
  .of fun x i => if a (x,u) = i then conditional w u x / (labelMass w a u i + r) else 0

theorem ringMass_nonneg {w : X × U → ℝ} (hw : ∀ xu, 0 ≤ w xu) (u : U) : 0 ≤ ringMass w u :=
  sum_nonneg fun _ _ => hw _

theorem conditional_nonneg {w : X × U → ℝ} (hw : ∀ xu, 0 ≤ w xu) (u : U) (x : X) :
    0 ≤ conditional w u x :=
  div_nonneg (hw _) (ringMass_nonneg hw u)

theorem labelMass_nonneg {w : X × U → ℝ} (hw : ∀ xu, 0 ≤ w xu) (a : X × U → I)
    (u : U) (i : I) : 0 ≤ labelMass w a u i :=
  Clamp.mass_nonneg (conditional_nonneg hw u) (fun x => a (x,u)) i

theorem ringMass_mul_labelMass [Fintype U] [DecidableEq U] (w : X × U → ℝ) (a : X × U → I)
    (u : U) (i : I) (hw : ∀ xu, 0 ≤ w xu) :
    ringMass w u * labelMass w a u i = Redraw.mass (Label.tag a) w (i,u) := by
  rw [Label.mass_tag]
  unfold labelMass Clamp.mass
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : a (x,u) = i
  · rw [ite_eq_left hx,ite_eq_left hx]
    by_cases h : ringMass w u = 0
    · have hz : w (x,u) = 0 :=
        le_antisymm ((single_le_sum (fun y _ => hw (y,u)) (mem_univ x)).trans_eq h) (hw _)
      rw [h,zero_mul,hz]
    rw [conditional,mul_comm,div_mul_cancel₀ _ h]
  rw [ite_eq_right hx,ite_eq_right hx,mul_zero]

theorem regularColumn_nonneg {w : X × U → ℝ} (hw : ∀ xu, 0 ≤ w xu) (a : X × U → I)
    {r : ℝ} (hr : 0 < r) (u : U) (x : X) (i : I) :
    0 ≤ regularColumn w a r u x i :=
  ite_nonneg (div_nonneg (conditional_nonneg hw u x)
    (add_pos_of_nonneg_of_pos (labelMass_nonneg hw a u i) hr).le) le_rfl

theorem regularColumn_support (w : X × U → ℝ) (a : X × U → I)
    (r : ℝ) (u : U) (x : X) (i : I) (hx : a (x,u) ≠ i) :
    regularColumn w a r u x i = 0 :=
  ite_eq_right hx

theorem sum_regularColumn (w : X × U → ℝ) (a : X × U → I)
    (r : ℝ) (u : U) (i : I) :
    ∑ x, regularColumn w a r u x i = labelMass w a u i / (labelMass w a u i + r) := by
  conv_rhs => lhs; unfold labelMass Clamp.mass
  simp only [regularColumn,Matrix.of_apply,sum_div,ite_div,zero_div]

theorem regularColumn_le_cond [Fintype U] [DecidableEq U] {w : X × U → ℝ} (hw : ∀ xu, 0 ≤ w xu) (a : X × U → I)
    {r : ℝ} (hr : 0 < r) (u : U) (x : X) (i : I) :
    regularColumn w a r u x i ≤ Label.cond a w u x i := by
  simp only [regularColumn,Label.cond,Matrix.of_apply]
  split_ifs with hx
  · rw [conditional,div_div]
    let d := Redraw.mass (Label.tag a) w (i,u)
    have he : ringMass w u * (labelMass w a u i + r) = d + ringMass w u * r := by
      rw [mul_add,ringMass_mul_labelMass w a u i hw]
    rw [he]
    by_cases hd : d = 0
    · have hz := Redraw.weight_eq_zero hw hd (show Label.tag a (x,u) = (i,u) from congrArg (fun j => (j,u)) hx)
      simp only [hz,zero_div,le_refl]
    exact div_le_div_of_nonneg_left (hw _) (lt_of_le_of_ne
      (Redraw.mass_nonneg (Label.tag a) hw (i,u)) (Ne.symm hd))
      (le_add_of_nonneg_right (mul_nonneg (ringMass_nonneg hw u) hr.le))
  · exact le_rfl

theorem labelMass_ratio_nonneg {w : X × U → ℝ} (hw : ∀ xu, 0 ≤ w xu) (a : X × U → I)
    {r : ℝ} (hr : 0 < r) (u : U) (i : I) :
    0 ≤ labelMass w a u i / (labelMass w a u i + r) :=
  div_nonneg (labelMass_nonneg hw a u i)
    (add_pos_of_nonneg_of_pos (labelMass_nonneg hw a u i) hr).le

theorem labelMass_ratio_le_one {w : X × U → ℝ} (hw : ∀ xu, 0 ≤ w xu) (a : X × U → I)
    {r : ℝ} (hr : 0 < r) (u : U) (i : I) :
    labelMass w a u i / (labelMass w a u i + r) ≤ 1 := by
  apply (div_le_iff₀ (add_pos_of_nonneg_of_pos (labelMass_nonneg hw a u i) hr)).mpr
  simpa only [one_mul] using le_add_of_nonneg_right hr.le

theorem labelMass_loss [Fintype U] [DecidableEq U] {w : X × U → ℝ} (hw : ∀ xu, 0 ≤ w xu) (a : X × U → I)
    {r : ℝ} (hr : 0 < r) (u : U) (i : I) :
    Redraw.mass (Label.tag a) w (i,u) * (1 - labelMass w a u i / (labelMass w a u i + r)) ≤
      ringMass w u * r := by
  let α := labelMass w a u i
  have hα : 0 < α + r := add_pos_of_nonneg_of_pos (labelMass_nonneg hw a u i) hr
  have h : 1 - α / (α + r) = r / (α + r) := by
    rw [← div_self hα.ne',← sub_div]
    congr 1
    ring
  rw [← ringMass_mul_labelMass w a u i hw]
  change ringMass w u * α * (1 - α / (α + r)) ≤ _
  rw [h,mul_assoc]
  calc
    _ = ringMass w u * (α / (α + r) * r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (labelMass_ratio_le_one hw a hr u i) hr.le)
      (ringMass_nonneg hw u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset
end
