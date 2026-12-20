module

public import ONModel3D.StatisticalMechanics.CenterKernel.Plan

/-! A common exceptional event under either marginal of the coupling,
center-kernel/rigid.md, lines 85–90. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory

variable {N : ℕ+} {S : Finset Site} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {π : ProbabilityMeasure (Pattern N S × Pattern N S)}

theorem Plan.bad (hπ : Plan S μ ν π) (ω : SpinConfiguration N)
    {g : SpinConfiguration N → Prop} (hm : MeasurableSet {σ | g σ})
    (hd : DependsOn g (S : Set Site)) :
    π.toMeasure.real {z | g (fillRegion S ω z.1) ∨ g (fillRegion S ω z.2)} ≤
      (mass μ ν).real {σ | g σ} := by
  let E := fillRegion S ω ⁻¹' {σ | g σ}
  have hE : MeasurableSet E := (continuous_fill S ω).measurable hm
  have he : read S ⁻¹' E = {σ | g σ} := by
    ext σ
    change g (fillRegion S ω (read S σ)) ↔ g σ
    exact Iff.of_eq (hd fun x hx => by simp [fillRegion, read, show x ∈ S from hx])
  change π.toMeasure.real (Prod.fst ⁻¹' E ∪ Prod.snd ⁻¹' E) ≤ _
  refine (measureReal_union_le _ _).trans_eq ?_
  rw [← map_measureReal_apply measurable_fst hE, ← map_measureReal_apply measurable_snd hE,
    hπ.left, hπ.right, map_measureReal_apply (continuous_read S).measurable hE,
    map_measureReal_apply (continuous_read S).measurable hE, he, mass, measureReal_add_apply]

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
