module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Cost
import Mathlib.Tactic.Positivity

/-! Use the real spatial weights on a complex activity space by
estimating each of its rows. This avoids changing the analytic domain. -/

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

def Weighted (r : X → ℝ) (v : ↥(c.space ℂ G)) (B : ℝ) :=
  ∀ x, ∑ i ∈ c.live with x ∈ i, exp (height r i) * ‖c.atSet ℂ G i v‖ ≤ B

omit [Fintype X] in
theorem Weighted.mono (h : Weighted r v A) (hb : A ≤ B) : Weighted r v B :=
  fun x => (h x).trans hb

omit [Fintype X] in
theorem Weighted.sum {I : Type} {u : I → ↥(c.space ℂ G)} {T : Finset I} {b : I → ℝ}
    (h : ∀ i ∈ T, Weighted r (u i) (b i)) :
    Weighted r (∑ i ∈ T, u i) (∑ i ∈ T, b i) := by
  intro x
  refine le_trans ?_ (sum_le_sum fun i hi => h i hi x)
  rw [sum_comm (s := T)]
  refine sum_le_sum fun j _ => ?_
  rw [map_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
