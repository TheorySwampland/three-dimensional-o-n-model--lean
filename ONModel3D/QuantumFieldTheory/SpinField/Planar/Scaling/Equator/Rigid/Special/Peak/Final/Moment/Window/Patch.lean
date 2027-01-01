module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Window.Hat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local pieces and the remainder can be tested against the same unit seminorm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Metric
open QFTInfra.Foundation (Point)

namespace Test

variable {x p : Point 2} {g : Point 2 → ℝ}

theorem patch_test (h : Test 1 x g) {v : Point 2 → ℝ}
    (hv : ∀ p, v p ∈ Icc (0:ℝ) 1)
    (hs : ∀ y z, |v y - v z| ≤ 4*dist y z^(1/8:ℝ)) : Test 1 x (patch g v) := by
  have ht (p) : |v p| ≤ 1 := (abs_of_nonneg (hv p).1).trans_le (hv p).2
  refine ⟨fun _ hy => h.localized (patch_support hy).1,fun y => ?_,fun y z => ?_⟩
  · rw [patch,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 5),abs_mul]
    have he := (mul_le_of_le_one_left (abs_nonneg (g y)) (ht y)).trans (h.bounded y)
    linarith only [he]
  have he := h.smooth y z
  rw [div_one] at he
  have hu := mul_le_of_le_one_left (abs_nonneg (g y-g z)) (ht y)
  have hw := mul_le_of_le_one_right (abs_nonneg (v y-v z)) (h.bounded z)
  unfold patch
  rw [div_one,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<5),
    show v y*g y-v z*g z = v y*(g y-g z) + (v y-v z)*g z by ring]
  have hj := abs_add_le (v y*(g y-g z)) ((v y-v z)*g z)
  rw [abs_mul,abs_mul] at hj
  linarith only [hs y z,he,hu,hw,hj]

def rest (p y : Point 2) := 1-hat p y

theorem rest_mem (p y : Point 2) : rest p y ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (hat_mem p y).2,sub_le_self _ (hat_mem p y).1⟩

theorem rest_smooth (p y z : Point 2) :
    |rest p y-rest p z| ≤ 4*dist y z^(1/8:ℝ) := by
  rw [rest,rest,sub_sub_sub_cancel_left,abs_sub_comm]
  exact hat_smooth p y z

theorem patch_eq (p : Point 2) (g : Point 2 → ℝ) :
    (5:ℝ) • (patch g (hat p) + patch g (rest p)) = g := by
  funext y
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,patch,rest]
  ring

end Test

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
