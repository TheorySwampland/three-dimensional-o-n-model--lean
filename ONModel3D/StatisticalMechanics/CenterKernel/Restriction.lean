module

public import ONModel3D.StatisticalMechanics.CenterKernel.Plan

/-! Restrict a coupling to the strip while retaining every subinterval
distance, center-kernel/rigid.md, lines 12–26 and 85–90, and latent.md,
line 63. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory

variable {N : ℕ+} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {ρ : ProbabilityMeasure (SpinConfiguration N × SpinConfiguration N)}

def restrictPair (S : Finset Site) (ρ : ProbabilityMeasure (SpinConfiguration N × SpinConfiguration N)) :
    ProbabilityMeasure (Pattern N S × Pattern N S) :=
  ρ.map (Prod.map (read S) (read S))

theorem plan_restrictPair (S : Finset Site) (hfst : ρ.toMeasure.map Prod.fst = μ.toMeasure)
    (hsnd : ρ.toMeasure.map Prod.snd = ν.toMeasure) :
    Plan S μ ν (restrictPair S ρ) := by
  have hr := (continuous_read (N := N) S).measurable
  constructor
  · rw [restrictPair, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_fst (hr.prodMap hr), ← hfst, Measure.map_map hr measurable_fst]
    rfl
  · rw [restrictPair, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_snd (hr.prodMap hr), ← hsnd, Measure.map_map hr measurable_snd]
    rfl

theorem real_restrictPair (S : Finset Site)
    (ρ : ProbabilityMeasure (SpinConfiguration N × SpinConfiguration N))
    {A : Set (Pattern N S × Pattern N S)} (ha : MeasurableSet A) :
    (restrictPair S ρ).toMeasure.real A =
      ρ.toMeasure.real {z | (read S z.1, read S z.2) ∈ A} := by
  have hr := (continuous_read (N := N) S).measurable
  rw [restrictPair, ProbabilityMeasure.toMeasure_map]
  exact map_measureReal_apply (hr.prodMap hr) ha

theorem distance_fill_read {S T : Finset Site} (h : T ⊆ S) (ω σ τ : SpinConfiguration N) :
    distance T (fillRegion S ω (read S σ)) (fillRegion S ω (read S τ)) = distance T σ τ := by
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [fillRegion, dite_eq_left (h hx), read]

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
