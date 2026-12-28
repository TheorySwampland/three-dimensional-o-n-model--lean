module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Test
import Mathlib.Analysis.Analytic.Constructions

/-! Analyticity at the chart center supplies the absolute majorants
for both reference one-forms on all sufficiently small balls. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    {Ω : (ι → ℝ) → (ι → ℝ) →L[ℝ] T}

theorem convergent_of_analytic (hΩ : AnalyticAt ℝ Ω 0) :
    ∃ C, ∀ᶠ r in 𝓝[>] (0 : ℝ), Convergent Ω C r := by
  let e (i : ι) := (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)
  have ha (i : ι) : AnalyticAt ℝ (fun y => Ω y (direction y i)) 0 :=
    ((ContinuousLinearMap.id ℝ ((ι → ℝ) →L[ℝ] T)).analyticAt_bilinear _).comp
      (hΩ.prod ((e i).analyticAt _))
  choose p hp using ha
  refine ⟨fun i => coordinate (p i), ?_⟩
  filter_upwards [eventually_all.mpr fun i => coordinate_expansion (p i) (hp i),
    self_mem_nhdsWithin] with r hr hr'
  exact ⟨hr', fun i => (hr i).1, fun i => (hr i).2⟩

variable [CompleteSpace E] {φ : (ι → ℝ) → E} {Z : (ι → ℝ) → T}
    {W : (ι → ℝ) → E →L[ℝ] T}

omit [DecidableEq ι] in
theorem analytic_form (hφ : AnalyticAt ℝ φ 0) (hz : AnalyticAt ℝ Z 0)
    (hw : AnalyticAt ℝ W 0) : AnalyticAt ℝ (form φ Z W) 0 :=
  hz.fderiv.sub (((ContinuousLinearMap.compL ℝ (ι → ℝ) E T).analyticAt_bilinear _).comp
    (hw.prod hφ.fderiv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
