module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Logarithm.Bound
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Holomorphy of the chosen logarithm at every point of a controlled
family. The activity variables may depend on a Banach parameter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Logarithm

open Finset
open scoped Classical

variable {I E : Type*} {G : Gas I} {s : Finset I} {w : I → ℝ}
    [NormedAddCommGroup E] {x : E}

theorem polynomial {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    (G : Gas I) {a : E → I → 𝕜} (ha : ∀ i ∈ s, AnalyticAt 𝕜 (fun z => a z i) x) :
    AnalyticAt 𝕜 (fun z => G.partition (a z) s) x := by
  unfold Gas.partition
  exact analyticAt_fun_sum _ fun t ht => analyticAt_fun_prod _ fun i hi =>
    ha i ((G.mem_families.mp ht).1 hi)

theorem analytic [NormedSpace ℂ E] (rank : I → ℕ) {a : E → I → ℂ} (h : G.Small (a x) w s)
    (ha : ∀ i ∈ s, AnalyticAt ℂ (fun z => a z i) x) :
    AnalyticAt ℂ (fun z => value G rank (a z) s) x := by
  have hp (t : Finset I) (ht : t ⊆ s) : AnalyticAt ℂ (fun z => G.partition (a z) t) x :=
    polynomial G (fun i hi => ha i (ht hi))
  unfold value
  refine analyticAt_fun_sum _ fun i hi => ?_
  have ht : before rank s i ⊆ s := filter_subset _ _
  have hr : AnalyticAt ℂ (fun z => ratio G rank (a z) s i) x :=
    (hp _ (insert_subset hi ht)).div (hp _ ht) (h.restrict ht).nonzero
  exact hr.clog (slit rank h hi)

theorem real_analytic [NormedSpace ℝ E] {a : E → I → ℝ} (h : G.Small (a x) w s)
    (ha : ∀ i ∈ s, AnalyticAt ℝ (fun z => a z i) x) :
    AnalyticAt ℝ (fun z => G.pressure (a z) s) x :=
  (analyticAt_log h.positive).comp_of_eq (polynomial G ha) rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Logarithm
