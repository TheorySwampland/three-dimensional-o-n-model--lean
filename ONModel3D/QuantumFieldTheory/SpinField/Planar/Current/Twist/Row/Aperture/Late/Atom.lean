module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Census
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Local
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Attach

/-! The cost of one specified visit is obtained by inserting one primitive. A second visit, even at the same vertex, incurs one further primitive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Record.Contact (spendAt)
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
  (g : Bridge.Graph I E) (a b : I) (w : List I)

def fee (F : Reading I) :=
  bare g a b w * integrate w F 1 / Z g 1

def atom (L : List I) :=
  bare g a b w * integrate (L++w) (Z g) 1 / Z g 1

theorem fee_nil : fee g a b w (Z g) = ordinary g 1 a b w := by
  rw [fee,bare_vacuum,mul_comm,ENNReal.mul_div_cancel_right (Z_pos g 1).ne' (Z_top g 1)]

theorem fee_add {F H : Reading I} (hf : Measurable F) :
    fee g a b w (fun r => F r + H r) = fee g a b w F + fee g a b w H := by
  rw [fee,integrate_add w hf,mul_add,ENNReal.add_div]
  rfl

theorem fee_scale {F : Reading I} (hf : Measurable F) (c : ℝ≥0∞) :
    fee g a b w (fun r => c * F r) = c * fee g a b w F := by
  rw [fee,integrate_smul w hf,mul_left_comm,mul_div_assoc]
  rfl

theorem fee_sum (S : Finset I) (F : I → Reading I) (hf : ∀ i, Measurable (F i)) :
    fee g a b w (fun r => ∑ i ∈ S, F i r) = ∑ i ∈ S, fee g a b w (F i) := by
  rw [fee,Scaling.Record.Contact.integrate_finset S F hf,Finset.mul_sum,ENNReal.sum_div]
  rfl

theorem fee_mono {F H : Reading I} (h : ∀ r, 0 ≤ r → r ≤ 1 → F r ≤ H r) :
    fee g a b w F ≤ fee g a b w H :=
  ENNReal.div_le_div_right (mul_le_mul_right (integrate_mono w zero_le_one le_rfl h) _) _

omit [Fintype I] in
theorem one_primitive (x : I) {F : Reading I} (hf : Measurable F) :
    integrate w (spend x 1 F) 1 = w.count x * integrate (x::w) F 1 := by
  rw [integrate_spend x w hf (show (1:I→ℝ) x ≤ 1 from le_rfl),spend,Pi.one_apply,
    sub_self,ENNReal.ofReal_zero,zero_mul,zero_add]
  rfl

theorem fee_single (x : I) :
    fee g a b w (spend x 1 (Z g)) = w.count x * atom g a b w [x] := by
  rw [fee,one_primitive w x (measurable_Z g),mul_left_comm,mul_div_assoc]
  rfl

theorem fee_pair (x y : I) :
    fee g a b w (spend y 1 (spend x 1 (Z g))) =
      w.count y * ((y::w).count x * atom g a b w [x,y]) := by
  rw [fee,one_primitive w y (measurable_spend x 1 (measurable_Z g)),
    one_primitive (y::w) x (measurable_Z g),mul_left_comm,mul_div_assoc,
    mul_left_comm (bare g a b w),mul_div_assoc]
  rfl

theorem marked_atom (x : I) :
    Marked.read g 1 a b (spendAt x) w = w.count x * atom g a b w [x] := by
  rw [← fee_single,fee]
  have he : spend x 1 (Z g) = Z g * spendAt x := by
    funext r
    exact mul_comm ..
  rw [he,bare_word g (Scaling.Record.Contact.measurable_spend x),mul_comm,
    ENNReal.mul_div_cancel_right (Z_pos g 1).ne' (Z_top g 1)]

theorem atom_comm (x y : I) : atom g a b w [x,y] = atom g a b w [y,x] := by
  simp only [atom,List.cons_append,List.nil_append,integrate]
  rw [primitive_comm x y (measurable_integrate w (measurable_Z g))]

theorem atom_reverse (L : List I) : atom g a b w.reverse L = atom g b a w L := by
  rw [atom,atom,Chain.Site.bare_reverse,Signed.integrate_append,Signed.integrate_append,
    Signed.integrate_reverse w (measurable_Z g)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late
