module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Algebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare two scalar readings in the units of one wall. The same
vector is subtracted at that wall before estimating their difference.
The scalar is transported with weight three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open NonGaussian Set Real
open Stress.Fixed Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter

def inUnit (x t : ℝ) (A : Observable) := exp (3*(x-t)) • A

theorem inUnit_comp (x t s : ℝ) (A : Observable) :
    inUnit x t (inUnit t s A) = inUnit x s A := by
  rw [inUnit,inUnit,smul_smul,← exp_add,show 3*(x-t)+3*(t-s) = 3*(x-s) by ring,inUnit]

theorem inUnit_self (t : ℝ) (A : Observable) : inUnit t t A = A := by
  rw [inUnit,sub_self,mul_zero,exp_zero,one_smul]

theorem inUnit_sub (x t : ℝ) (A B : Observable) :
    inUnit x t (A-B) = inUnit x t A - inUnit x t B := smul_sub ..

theorem inUnit_price (x t : ℝ) (A : Observable) (n : ℕ) :
    prediction (inUnit x t A) n = exp (3*(x-t)) * prediction A n := by
  rw [inUnit,prediction_smul,abs_of_pos (exp_pos _)]

structure Common (ν : Grid.Law) (V : Fin 3 → Observable) (x H d : ℝ) (A : Observable) : Prop where
  read : Reading ν (exp x/2) A
  price : prediction A ⌊exp x⌋₊ ≤ H * exp d
  bounded : ∀ i, IsBoundedObservable (defect (exp x) V A i)
  error : m (exp x) (defect (exp x) V A) ≤ H * exp (-4*d)

variable {ν : Grid.Law} {V : Fin 3 → Observable} {x t H d : ℝ} {A B : Observable}

theorem Common.diff_read (ha : Common ν V x H d A) (hb : Common ν V x H d B) (t : ℝ) :
    Reading ν (exp x/2) (inUnit t x (A-B)) :=
  (ha.read.sub hb.read).smul _

theorem Common.diff_price (ha : Common ν V x H d A) (hb : Common ν V x H d B)
    (hh : 0 ≤ H) (ht : t-x ≤ d) :
    prediction (inUnit t x (A-B)) ⌊exp x⌋₊ ≤ 2*H * exp (4*d) := by
  have h₁ := prediction_add_le ha.read.bounded (hb.read.bounded.smul (-1)) ⌊exp x⌋₊
  rw [prediction_smul,abs_neg,abs_one,one_mul,neg_one_smul,← sub_eq_add_neg] at h₁
  have h₂ := h₁.trans (add_le_add ha.price hb.price)
  rw [inUnit_price]
  refine (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le).trans ?_
  calc
    _ = 2*H * (exp (3*(t-x)) * exp d) := by ring
    _ ≤ 2*H * exp (4*d) := by
      rw [← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [ht]))
        (mul_nonneg zero_le_two hh)

theorem Common.diff_grad (ha : Common ν V x H d A) (hb : Common ν V x H d B)
    (hh : 0 ≤ H) (ht : t-x ≤ d) :
    m (exp x) (grad (exp x) (inUnit t x (A-B))) ≤ 6*H * exp (-d) := by
  have h₁ : grad (exp x) (A-B) =
      (3:ℝ) • (defect (exp x) V A - defect (exp x) V B) := by
    rw [defect,defect,add_sub_add_left_eq_sub,← smul_sub,smul_smul,grad_sub]
    norm_num
  rw [inUnit,grad_smul,h₁,smul_smul,m_smul,abs_of_pos (mul_pos (exp_pos _) (by norm_num))]
  have h₂ := (m_sub_le ha.bounded hb.bounded (exp x)).trans (add_le_add ha.error hb.error)
  refine (mul_le_mul_of_nonneg_left h₂ (mul_pos (exp_pos _) (by norm_num)).le).trans ?_
  calc
    _ = 6*H * (exp (3*(t-x)) * exp (-4*d)) := by ring
    _ ≤ 6*H * exp (-d) := by
      rw [← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [ht]))
        (mul_nonneg (by norm_num) hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
end
