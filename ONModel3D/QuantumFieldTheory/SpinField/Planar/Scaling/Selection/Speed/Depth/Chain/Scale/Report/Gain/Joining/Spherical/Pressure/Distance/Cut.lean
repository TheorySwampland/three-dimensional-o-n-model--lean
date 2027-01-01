module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Weight
import Mathlib.Tactic.Positivity

/-! Restrict a perturbation to supports above a prescribed height.
Its unweighted norm then pays an inverse exponential. -/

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

def cut (r : X → ℝ) (a : ℝ) (v : ↥(c.space ℂ G)) : ↥(c.space ℂ G) :=
  c.chart ℂ G fun i => if a ≤ height r i.val then c.atSet ℂ G i.val v else 0

omit [Fintype X] in
theorem cut_apply (a : ℝ) (v : ↥(c.space ℂ G)) (r : X → ℝ) {i : Finset X}
    (hi : i ∈ c.live) :
    c.atSet ℂ G i (cut r a v) = if a ≤ height r i then c.atSet ℂ G i v else 0 := by
  rw [cut,c.atSet_apply ℂ G _ _ hi]

theorem Weighted.bound (h : Weighted r v B) (hb : 0 ≤ B) (a : ℝ) :
    ‖cut r a v‖ ≤ exp (-a) * B := by
  refine (c.family ℂ G).bound _ _ (by positivity) fun x =>
    le_trans ?_ (mul_le_mul_of_nonneg_left (h x) (exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  change ‖c.atSet ℂ G i (cut r a v)‖ ≤ _
  rw [cut_apply _ _ _ (mem_filter.mp hi).1,← mul_assoc,← exp_add]
  split
  · exact le_mul_of_one_le_left (norm_nonneg _) (one_le_exp_iff.mpr (by rw [add_comm,← sub_eq_add_neg]; exact sub_nonneg.mpr ‹_›))
  rw [norm_zero]
  exact mul_nonneg (exp_pos _).le (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
