module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction.Input

/-! Restrict the full lattice experiment to any cofinal sequence of rows.
The dyadic levels in the inner expansion are unchanged. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold

open Filter PhaseDiagram Synchronous Projection Determinant Direction

variable {β ρ B U : ℝ} {F : ℕ → Frame} {s n J k u : ℕ → ℕ} {X : ℕ → Reading}
  {A : ℕ → ℝ} {D : ℕ → ℕ → ℝ}

theorem Orbit.Inside.reindex (h : Orbit.Inside D n U k A) (hu : Tendsto u atTop atTop) :
    Orbit.Inside (D ∘ u) (n ∘ u) U k A :=
  ⟨h.cofinal,h.positive,fun j => (h.limit j).comp hu,fun j => (h.height j).comp hu,
    fun j => hu.eventually (h.history j)⟩

theorem Direction.Calibrated.reindex (h : Calibrated β F) (hu : Tendsto u atTop atTop) :
    Calibrated β (F ∘ u) := by
  obtain ⟨S,d,b,K,C,hK,hsep,he⟩ := h
  exact ⟨S ∘ u,d ∘ u,b ∘ u,K,C,hK,hsep,hu.eventually he⟩

theorem Step.Drift.reindex (h : Step.Drift β F s) (hu : Tendsto u atTop atTop) :
    Step.Drift β (F ∘ u) (s ∘ u) := by
  refine ⟨fun B => hu.eventually (h.outside B),?_⟩
  filter_upwards [h.bound] with B hB
  obtain ⟨p,C,hp,hC,he⟩ := hB
  exact ⟨p,C,hp,hC,hu.eventually he⟩

theorem Determinant.Signal.reindex (h : Signal β F s J B) (hu : Tendsto u atTop atTop) :
    Signal β (F ∘ u) (s ∘ u) (J ∘ u) B := by
  obtain ⟨a,ha,he⟩ := h.amplitude
  obtain ⟨C,hC,hn⟩ := h.norm
  exact ⟨h.base,h.far.comp hu,⟨a,ha,hu.eventually he⟩,⟨C,hC,hu.eventually hn⟩,
    hu.eventually h.positive,hu.eventually h.exterior⟩

theorem Contradiction.Input.reindex (h : Contradiction.Input β F s n J X ρ B)
    (hu : Tendsto u atTop atTop) :
    Contradiction.Input β (F ∘ u) (s ∘ u) (n ∘ u) (J ∘ u) (X ∘ u) ρ B := by
  refine ⟨h.nonneg,h.upper,h.gap,h.grow.comp hu,hu.eventually h.support,hu.eventually h.centered,
    ?_,h.peak.subseq hu,hu.eventually h.move,⟨h.scale.grow.comp hu,hu.eventually h.scale.unit,
      hu.eventually h.scale.sites⟩,h.drift.reindex hu,h.signal.reindex hu,h.calibrated.reindex hu⟩
  intro p hp
  obtain ⟨C,hC⟩ := h.initial p hp
  exact ⟨C,hu.eventually hC⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold
