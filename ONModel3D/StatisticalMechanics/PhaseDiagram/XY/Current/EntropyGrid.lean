module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyPartition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Limit

/-! The one-colour marginal bound for internal arrows. It is uniform in
the surrounding volume and therefore passes to the full lattice law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open Filter MeasureTheory

variable {Λ Ω : Finset Site} {β : ℝ}

theorem boxLaw_internal_le (c : Colour) (hβ : 0 ≤ β) (h : Λ ⊆ Ω)
    (k : Arrow ↥(internalBonds Λ) → ℕ) :
    (boxLaw c hβ Ω).toMeasure.real {m | m ∘ bothArrows (internalLift h) = k} ≤
      weight (fun _ => β/2) k / freePartition β Λ := by
  have he := law_atom_le (internalLift h) (bondCharge Ω) (interaction_nonneg c hβ Ω) k
  rw [partition_internal,interaction_internal] at he
  exact he

theorem volume_internal_le (c : Colour) (hβ : 0 ≤ β) (h : Λ ⊆ Ω)
    (k : Arrow ↥(internalBonds Λ) → ℕ) :
    (volume c hβ Ω).toMeasure.real (observation (bothArrows (internalEmbedding Λ)) k) ≤
      weight (fun _ => β/2) k / freePartition β Λ := by
  have hp : extendCounts Ω ⁻¹' observation (bothArrows (internalEmbedding Λ)) k =
      {m | m ∘ bothArrows (internalLift h) = k} := by
    ext m
    simp only [Set.mem_preimage,observation,Set.mem_ofPred_eq,extendCounts_internal h]
  rw [volume,ProbabilityMeasure.toMeasure_map,measureReal_def,
    Measure.map_apply (measurable_of_countable _) (measurable_observation _ _),hp]
  exact boxLaw_internal_le c hβ h k

theorem localMass_internal_le (c : Colour) (hβ : 0 ≤ β) (Λ : Finset Site)
    (k : Arrow ↥(internalBonds Λ) → ℕ) :
    localMass c β (bothArrows (internalEmbedding Λ)) k ≤
      weight (fun _ => β/2) k / freePartition β Λ :=
  le_of_tendsto (tendsto_probability c hβ _ k (Ω := id) (fun S => eventually_ge_atTop S))
    ((eventually_ge_atTop Λ).mono fun _ h => volume_internal_le c hβ h k)

/-- The current outside `Λ` has been summed out. The surviving denominator
is the free partition function even for the red current. -/
theorem limitLaw_internal_le (c : Colour) (hβ : 0 ≤ β) (Λ : Finset Site)
    (k : Arrow ↥(internalBonds Λ) → ℕ) :
    (limitLaw c hβ).toMeasure.real (observation (bothArrows (internalEmbedding Λ)) k) ≤
      weight (fun _ => β/2) k / freePartition β Λ := by
  rw [limitLaw_probability]
  exact localMass_internal_le c hβ Λ k

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
