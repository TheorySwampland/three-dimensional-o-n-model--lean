module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.JointLaw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Regular

/-! A continuous reading constant on almost every fiber is identified by
the common projected law. As in XY.BondAverage, use closed images of compact
sublevel sets, without choosing representatives of the fibers. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open MeasureTheory

section

variable {Ω E : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
  {μ ν : Measure Ω} {p : Ω → E} {F : Ω → ℝ}

private theorem fiber_sublevel (hp : Continuous p) (hf : Continuous F)
    (hμ : ∀ᵐ σ ∂μ, ∀ τ, p σ = p τ → F σ = F τ) (a : ℝ) :
    μ.map F (Set.Iic a) = μ.map p (p '' (F ⁻¹' Set.Iic a)) := by
  have hc : IsClosed (p '' (F ⁻¹' Set.Iic a)) :=
    ((isClosed_Iic.preimage hf).isCompact.image hp).isClosed
  rw [Measure.map_apply hf.measurable measurableSet_Iic, Measure.map_apply hp.measurable
    hc.measurableSet]
  apply measure_congr
  filter_upwards [hμ] with σ hσ
  constructor
  · exact fun hs => ⟨σ, hs, rfl⟩
  · rintro ⟨τ, hτ, he⟩
    exact (hσ τ he.symm).trans_le hτ

theorem map_eq_of_fibers [IsFiniteMeasure μ] (hp : Continuous p) (he : μ.map p = ν.map p)
    (hf : Continuous F) (hμ : ∀ᵐ σ ∂μ, ∀ τ, p σ = p τ → F σ = F τ)
    (hν : ∀ᵐ σ ∂ν, ∀ τ, p σ = p τ → F σ = F τ) : μ.map F = ν.map F := by
  apply Measure.ext_of_Iic
  intro a
  rw [fiber_sublevel hp hf hμ, fiber_sublevel hp hf hν, he]

theorem integral_eq_of_fibers [IsFiniteMeasure μ] (hp : Continuous p) (he : μ.map p = ν.map p)
    (hf : Continuous F) (hμ : ∀ᵐ σ ∂μ, ∀ τ, p σ = p τ → F σ = F τ)
    (hν : ∀ᵐ σ ∂ν, ∀ τ, p σ = p τ → F σ = F τ) :
    (∫ σ, F σ ∂μ) = ∫ σ, F σ ∂ν := by
  have h := congrArg (fun ρ : Measure ℝ => ∫ t, t ∂ρ) (map_eq_of_fibers hp he hf hμ hν)
  simpa only [integral_map hf.measurable.aemeasurable
    (show AEStronglyMeasurable (fun t : ℝ => t) _ from continuous_id.aestronglyMeasurable)] using h

end

open QuantumFieldTheory.SpinField.Critical.Activation (pr continuous_pr)
open QuantumFieldTheory.SpinField.Critical.Charge (discRadius)

variable {N : ℕ+} {i j : Fin N} {β γ : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem integral_eq_of_jointLaw (hij : i ≠ j) (hg : IsGibbsState β μ) (hh : IsGibbsState γ ν)
    (he : μ.toMeasure.map (fun σ => (pr i j σ, bondField N σ)) =
      ν.toMeasure.map (fun σ => (pr i j σ, bondField N σ)))
    {F : SpinConfiguration N → ℝ} (hf : Continuous F)
    (hF : ∀ σ τ, XY.SquareRegular (Length.exteriorAngle i j σ) →
      (∀ x, 0 < discRadius (pr i j σ x)) → pr i j σ = pr i j τ →
      bondField N σ = bondField N τ → F σ = F τ) :
    (∫ σ, F σ ∂μ.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
  have h {δ : ℝ} {ρ : ProbabilityMeasure (SpinConfiguration N)} (hρ : IsGibbsState δ ρ) :
      ∀ᵐ σ ∂ρ.toMeasure, ∀ τ, (pr i j σ, bondField N σ) = (pr i j τ, bondField N τ) →
        F σ = F τ := by
    filter_upwards [ae_squareRegular hij hρ, ae_all_iff.mpr (ae_discRadius_pr_pos hρ hij)]
      with σ hs hr τ ht
    exact hF σ τ hs hr (congrArg Prod.fst ht) (congrArg Prod.snd ht)
  exact integral_eq_of_fibers ((continuous_pr i j).prodMk (bondField N).continuous)
    he hf (h hg) (h hh)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
