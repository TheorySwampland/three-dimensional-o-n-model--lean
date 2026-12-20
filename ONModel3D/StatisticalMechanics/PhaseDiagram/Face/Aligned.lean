module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Basic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.AmplitudeBound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Stationary

/-! The distinguished coordinate survives projection away from two
other axes. A stationary aligned cluster therefore stays on the same
magnetization support face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Activation (Record pr measurable_pr)
open QuantumFieldTheory.SpinField.Critical.Amplitude
  (AlignedConstraints Saturated exists_aligned_cluster lowerMean)
open QuantumFieldTheory.SpinField.Critical.Charge (Residual)

variable {N : ℕ+} {β : ℝ} {i j e : Fin N}
  {μ κ : ProbabilityMeasure (SpinConfiguration N)}

theorem magnetization_eq_of_projection (hei : e ≠ i) (hej : e ≠ j)
    (hp : κ.toMeasure.map (pr i j) = μ.toMeasure.map (pr i j)) :
    magnetization κ e = magnetization μ e := by
  let d : Residual i j := ⟨e, hei, hej⟩
  let F (u : Record i j) := (u 0).val d
  have hc : Continuous F :=
    (EuclideanSpace.proj d).continuous.comp (continuous_subtypeVal.comp (continuous_apply 0))
  have he := congrArg (fun ρ : Measure (Record i j) => ∫ u, F u ∂ρ) hp
  dsimp only at he
  rw [integral_map (measurable_pr i j).aemeasurable hc.aestronglyMeasurable,
    integral_map (measurable_pr i j).aemeasurable hc.aestronglyMeasurable] at he
  rw [magnetization_apply, magnetization_apply]
  exact he

theorem IsMaximal.of_projection (hμ : IsMaximal β e μ) (hei : e ≠ i) (hej : e ≠ j)
    (ht : IsTranslationInvariant κ) (hg : IsGibbsState β κ)
    (hp : κ.toMeasure.map (pr i j) = μ.toMeasure.map (pr i j)) :
    IsMaximal β e κ :=
  ⟨ht, hg, (magnetization_eq_of_projection hei hej hp).trans hμ.coordinate⟩

theorem IsMaximal.exists_aligned (hμ : IsMaximal β e μ)
    (hij : i ≠ j) (hei : e ≠ i) (hej : e ≠ j) :
    ∃ κ : ProbabilityMeasure (SpinConfiguration N), IsMaximal β e κ ∧
      AlignedConstraints i j β μ (lowerMean i j β μ) κ := by
  obtain ⟨ρ, hρ⟩ := exists_aligned_cluster hij hμ.stationary hμ.gibbs
  obtain ⟨κ, ht, hg, hκ⟩ := AlignedConstraints.exists_stationary hμ.gibbs hρ
  exact ⟨κ, hμ.of_projection hei hej ht hg hκ.projected_eq, hκ⟩

theorem IsMaximal.saturated (hμ : IsMaximal β e μ)
    (hij : i ≠ j) (hβ : 0 < β) (hei : e ≠ i) (hej : e ≠ j) :
    Saturated i j β μ := by
  obtain ⟨κ, hκ, ha⟩ := hμ.exists_aligned hij hei hej
  refine saturated_of_lowerMean hij hβ.le hei hej hμ.dominated fun x => ?_
  exact (ha.lower x).trans_eq
    (square_integral_eq hβ hij hei.symm hej.symm hκ.dominated hμ.dominated ha.projected_eq x)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
