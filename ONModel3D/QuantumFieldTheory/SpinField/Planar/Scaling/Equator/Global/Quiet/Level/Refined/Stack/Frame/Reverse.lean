module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Reverse the angular step by central reflection at the marker. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Metric Biarc
open Bow.Fan (Chart Steady Sweep Wide radialSize)
open Latitude (widths belt)
open scoped RealInnerProductSpace

variable {o a b c r t m j E θ R χ ε : ℝ} {g : Chart} {z w k : ℂ}

theorem skew_switch (n p q : Space) :
    ⟪skew n p,p+(p-q)⟫ = ⟪skew n q,p⟫ := by
  simp only [dot,Matrix.vec3_dotProduct,skew_zero,skew_one,skew_two,PiLp.add_apply,
    PiLp.sub_apply]
  ring

theorem reverse_ordered {x : Space} {l : ℝ} (ha : a ∈ Ioc (0:ℝ) (1/10^6))
    (ht : |t| ≤ 10) (hm : |m| ≤ 1/10^6) (hχ : 0 < χ)
    (hr : 2/25 ≤ R) (hl : l ∈ Ioc 0 (2*R))
    (hx : ‖place a-x‖ ≤ 2*χ)
    (hg : R^2*χ/8 ≤ ⟪skew (l • triple t (-m) 1) x,place a⟫) :
    -(x 1 + a) ∈ Icc (χ/1000) (1000*χ) := by
  have he : -(x 1+a) = (place a + (place a-x)) 1+a := by
    rw [PiLp.add_apply,PiLp.sub_apply,place,triple_one]
    ring
  rw [he]
  apply ordered ha ht hm hχ hr hl
  · rwa [add_sub_cancel_left]
  rwa [skew_switch]

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
