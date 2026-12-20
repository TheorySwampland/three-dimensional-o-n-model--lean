module

public import ONModel3D.StatisticalMechanics.CenterKernel.Plan
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Passing between bounds on all strip couplings and their squared
transport cost, center-kernel/rigid.md, lines 19–26, and latent.md,
lines 38–63. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory

variable {N : ℕ+} {S : Finset Site} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {π : ProbabilityMeasure (Pattern N S × Pattern N S)}

theorem exists_plan (S : Finset Site) (μ ν : ProbabilityMeasure (SpinConfiguration N)) :
    ∃ π, Plan S μ ν π := by
  let P := μ.map (read S)
  let Q := ν.map (read S)
  exact ⟨P.prod Q, congrArg ProbabilityMeasure.toMeasure (P.map_fst_prod Q),
    congrArg ProbabilityMeasure.toMeasure (P.map_snd_prod Q)⟩

theorem le_transportSq {c : ℝ}
    (h : ∀ π, Plan S μ ν π → c ≤ ∫ z, squared S z ∂π.toMeasure) :
    c ≤ transportSq S μ ν := by
  obtain ⟨π, hπ⟩ := exists_plan S μ ν
  refine le_csInf ⟨_, π, hπ, rfl⟩ ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  exact h ρ hρ

theorem Plan.transportSq_le (hπ : Plan S μ ν π) :
    transportSq S μ ν ≤ ∫ z, squared S z ∂π.toMeasure := by
  refine csInf_le ⟨0, ?_⟩ ⟨π, hπ, rfl⟩
  rintro _ ⟨ρ, _, rfl⟩
  exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
