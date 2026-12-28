module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Uniform

/-!
# Analyticity inside the positive-width separation region

The endpoint maps are affine in the stress and spectator positions.
The finite expansion is therefore analytic while the expanded
configurations are separated.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
open Insertion.Radial (Index color dir)
open Shell.Visitor (physical labels sites points)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {m : ℕ} {Δ B t p : ℝ} {A : Tensor} {l : Fin m → Fin 2}
    {x : Point 2} {y : Config 2 m}

theorem points_analytic (t : ℝ) (i : Index) (v : Config 2 (m+1)) :
    AnalyticAt ℝ (fun w : Config 2 (m+1) => points t (w 0, Fin.tail w) i) v := by
  have ha (j : Fin (m+1)) : AnalyticAt ℝ (fun w : Config 2 (m+1) => w j) v :=
    (ContinuousLinearMap.proj j : Config 2 (m+1) →L[ℝ] Point 2).analyticAt v
  refine (analyticAt_pi_iff (f := fun a (w : Config 2 (m+1)) =>
    points t (w 0, Fin.tail w) i a)).mpr fun a => ?_
  cases a using Fin.cases with
  | zero => exact (ha 0).add analyticAt_const
  | succ a =>
    cases a using Fin.cases with
    | zero => exact (ha 0).sub analyticAt_const
    | succ j => exact ha j.succ

theorem finite_analytic (hG : Z.Profile ν z G) (Δ B : ℝ) (A : Tensor)
    (l : Fin m → Fin 2) {v : Config 2 (m+1)}
    (hc : Clear ![v 0] ![t] (Fin.tail v)) :
    AnalyticAt ℝ (finite G c Δ B A l t) v := by
  have he : finite G c Δ B A l t = fun w =>
      ∑ i : Index, Insertion.Radial.coefficient Δ B (Real.sqrt 2 * t) A i *
        target G c (labels l i) (points t (w 0, Fin.tail w) i) :=
    funext fun w => split_one G c Δ B A (w 0) t l (Fin.tail w)
  rw [he]
  refine Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ?_
  exact (hG.analytic_target (labels l i) (y := points t (v 0, Fin.tail v) i) (hc i)).comp
    (x := v) (f := fun w : Config 2 (m+1) => points t (w 0, Fin.tail w) i) (points_analytic t i v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active
end
