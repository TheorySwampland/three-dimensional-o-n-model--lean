module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Approx.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After normalization, freezing the moving kernel and
the macroscopic parameters loses only a square root of the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open Equator.Quiet.Profile.Insertion (kernel)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Approx

variable {A C h : ℝ} {F : Point 2 → Point 2 → ℝ} {b : Point 2 → ℝ}
    {q : Point 2 → Point 2} {y z p : Point 2}

namespace Data

variable (d : Data A h F b q)

include d

theorem zero (z : Point 2) (hp : 768 ≤ ‖p‖) :
    fiber F b q h z p = 0 ∧ central F z p = 0 := by
  by_cases he : fiber F b q h z p ≠ 0 ∨ central F z p ≠ 0
  · obtain ⟨hy,hz,hl⟩ := d.near he
    have hv := (d.parameters hy hz hl).1
    exact ⟨by simp only [fiber,form_zero hv hp,zero_mul],
      by rw [central,← origin_eq,form_zero origin_mem hp,zero_mul]⟩
  exact not_or.mp he |>.imp not_not.mp not_not.mp

theorem sqrt_le (hl : ‖y-z‖ ≤ 12*h*A) : √‖y-z‖ ≤ 4*A*√h := by
  have ha := d.radius
  have hh := d.positive
  rw [sqrt_le_iff,mul_pow,sq_sqrt hh.le]
  refine ⟨by positivity,?_⟩
  linarith only [hl,mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right ha.le d.one) hh.le,mul_nonneg ha.le hh.le]

theorem bound (hc : 1 ≤ C) (hf : UniformForm C) (z p : Point 2) :
    |fiber F b q h z p-central F z p| ≤ 16*C*A^4*√h := by
  have hp := zero_lt_one.trans_le hc
  have ha := d.radius
  by_cases he : fiber F b q h z p ≠ 0 ∨ central F z p ≠ 0
  swap
  · rw [not_or,not_not,not_not] at he
    rw [he.1,he.2,sub_zero,abs_zero]
    positivity
  let y := z-(h*b z) • p
  let a := input b q y z
  obtain ⟨hy,hz,hl⟩ := d.near he
  obtain ⟨hs,hd⟩ := d.parameters hy hz hl
  have h₁ : |Source.Motion.form a p - Source.Motion.form origin p| ≤ C * (12*(A^3*h)) :=
    ((hf _ hs p).2 origin origin_mem).trans (mul_le_mul_of_nonneg_left hd hp.le)
  have h₂ := (d.change y z hl).trans (mul_le_mul_of_nonneg_left (d.sqrt_le hl) ha.le)
  change |Source.Motion.form a p*F y z-kernel 1 p*F z z| ≤ _
  rw [← origin_eq,show Source.Motion.form a p*F y z-Source.Motion.form origin p*F z z =
    (Source.Motion.form a p-Source.Motion.form origin p)*F y z + Source.Motion.form origin p*(F y z-F z z) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  have hh : h ≤ √h := by
    refine le_of_sq_le_sq ?_ (sqrt_nonneg _)
    rw [sq_sqrt d.positive.le,sq]
    exact mul_le_of_le_one_right d.positive.le (by linarith only [d.tiny])
  refine (add_le_add (mul_le_mul h₁ (d.norm y z hl) (abs_nonneg _)
    ((abs_nonneg _).trans h₁)) (mul_le_mul (hf _ origin_mem p).1 h₂ (abs_nonneg _) hp.le)).trans ?_
  have hi : A^2 ≤ A^4 := pow_le_pow_right₀ d.one (by decide)
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ C*A^4 by positivity),
    mul_le_mul_of_nonneg_right hi (show 0 ≤ C*√h by positivity)]

end Data

end Approx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
