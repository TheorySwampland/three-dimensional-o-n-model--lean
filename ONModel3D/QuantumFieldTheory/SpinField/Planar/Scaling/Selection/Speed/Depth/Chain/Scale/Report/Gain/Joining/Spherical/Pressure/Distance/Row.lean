module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A weighted output row costs only the spread in height between
its active supports and the retained input cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Projection Finset Real
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
    {c : Canvas X} {d : Canvas Y}
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {H : Finset Y → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    {v : ↥(c.space ℂ G)} {z : ↥(d.space ℂ H)}
    {r : X → ℝ} {s : Y → ℝ} {A B : ℝ}

theorem row_bound (y : Y) {a b : ℝ}
    {x : ↥(d.space ℂ H)}
    (hh : ∀ j ∈ d.live, y ∈ j → d.atSet ℂ H j z = d.atSet ℂ H j x)
    (hs : ∀ j ∈ d.live, y ∈ j → d.atSet ℂ H j z ≠ 0 → height s j ≤ a + b) :
    ∑ j ∈ d.live with y ∈ j, exp (height s j) * ‖d.atSet ℂ H j z‖ ≤ exp (a+b)*‖x‖ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (d.root_bound ℂ H x y) (exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hj,hy⟩ := mem_filter.mp hj
  by_cases he : d.atSet ℂ H j z = 0
  · rw [he,norm_zero,mul_zero]
    exact mul_nonneg (exp_pos _).le (norm_nonneg _)
  rw [hh j hj hy]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hs j hj hy he)) (norm_nonneg _)

theorem decay {a k C : ℝ} (h : Weighted r v B) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hy : ‖z‖ ≤ exp (-k)*C*‖cut r (a-k/4) v‖) :
    exp (a+k/4)*‖z‖ ≤ exp (-k/2)*(C*B) := by
  have hx := hy.trans (mul_le_mul_of_nonneg_left (h.bound hb _)
    (mul_nonneg (exp_pos _).le hc))
  refine (mul_le_mul_of_nonneg_left hx (exp_pos _).le).trans_eq ?_
  calc
    _ = (exp (a+k/4)*exp (-k)*exp (-(a-k/4)))*(C*B) := by ring
    _ = _ := by rw [← exp_add,← exp_add,show a+k/4 + -k + -(a-k/4) = -k/2 by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
