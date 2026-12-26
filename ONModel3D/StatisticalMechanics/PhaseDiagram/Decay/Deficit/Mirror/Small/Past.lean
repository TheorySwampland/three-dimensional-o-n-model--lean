module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Appell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Overlap

/-! Pairing a front reading with its reflection gives the squared prediction given the past. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small

open Finset

open Table.Partition
open MeasureTheory

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Stiffness Markov CenterPlane
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {β : ℝ} {p : ℤ} {F : SpinConfiguration N → ℝ}

theorem phase (h : Threshold.BoundaryState β ν) : IsPhase β ν :=
  ⟨h.stationary, h.gibbs, le_antisymm (norm_magnetization_le h.stationary h.gibbs)
    (h.zero.trans_le (norm_nonneg _))⟩

theorem reindex_eq (p : ℤ) (σ : SpinConfiguration N) : reindex (mirror 0 p) σ = flip p σ := by
  funext x
  refine congrArg σ ?_
  change axisReflection 0 (2*p) x = reflect p x
  funext c
  fin_cases c <;> simp [axisReflection, reflect]

theorem front_given (h : Threshold.BoundaryState β ν) (hF : Continuous F)
    (hu : DependsOn F {x : Site | p ≤ x 0}) :
    condExp (past N p) ν.toMeasure F =ᵐ[ν.toMeasure] given ν (level 0 p) (fun σ => F (flip p σ)) := by
  have hi := hF.integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
  have hm := given_mirror h.pos (phase h) (i := 0) (c := p) hi
  simp only [reindex_eq] at hm
  exact (given_lower h.pos (phase h) 0 p hi
    (measurable_observed hF.measurable hu).stronglyMeasurable).trans hm.symm

theorem pairing (h : Threshold.BoundaryState β ν) (hF : Continuous F)
    (hu : DependsOn F {x : Site | p ≤ x 0}) :
    (∫ σ, F σ * F (flip p σ) ∂ν.toMeasure) =
      ∫ σ, condExp (past N p) ν.toMeasure F σ ^ 2 ∂ν.toMeasure := by
  let G := fun σ => F (flip p σ)
  have hc : Continuous G := hF.comp (continuous_flip p)
  have hd : DependsOn G (lower 0 p) := by
    intro σ τ he
    refine hu fun x hx => he _ ?_
    change p ≤ x 0 at hx
    change reflect p x 0 ≤ p
    simp [reflect]
    omega
  have hm := integral_mirror_sq h.pos (phase h)
    (hc.memLp_of_hasCompactSupport (.of_compactSpace _))
    (measurable_observed hc.measurable hd).stronglyMeasurable
  simp only [G, reindex_eq, flip_twice] at hm
  exact hm.trans (integral_congr_ae (by
    filter_upwards [front_given h hF hu] with σ hσ
    rw [hσ]))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small
end
