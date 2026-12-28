module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Gibbs.Local

/-! The finite Gibbs posterior as a field of blocks. Nested update,
exterior dependence and the one-tile Markov property hold at every
value of the noisy report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open StatisticalMechanics

namespace Block

variable (c : Site) (L : ℕ) {I : Type} [Fintype I] (S : I × Fin 2 → Observable)
    (hS : ∀ u, Measurable (S u)) (y : I × Fin 2 → ℝ)

def conditional (V : Finset Site) (σ : SpinConfiguration 2) :
    ProbabilityMeasure (SpinConfiguration 2) :=
  Posterior.conditioned S hS y (region c L V) σ

theorem agree_boundary {V : Finset Site} {σ τ : SpinConfiguration 2}
    (h : ∀ u ∉ V, (∃ v ∈ V, ‖u-v‖ ≤ 1) → (spins c L).agree u σ τ) :
    ∀ x ∈ region c L (collar V), σ x = τ x := by
  intro x hx
  obtain ⟨hu,hv⟩ := mem_collar.mp (mem_region.mp hx)
  exact h _ hu hv x (index_mem c L x)

def world (hlocal : ∀ u, Local L (S u)) {V₀ : Finset Site}
    (s : Probe.Score (spins c L) V₀ (conditional c L S hS y)) :
    Probe.World (SpinConfiguration 2) V₀ where
  toBlocks := spins c L
  law := conditional c L S hS y
  stay V σ := (Posterior.conditioned.fixed S hS y (region c L V) σ).mono
    (fun _ h => fixed_iff.mpr h)
  congr h := Posterior.conditioned_congr S hS y (fixed_iff.mp h)
  test := by
    intro V f A h
    exact Posterior.conditioned.test S hS y (region c L V) h
  tower := by
    intro U V hu σ f A h
    exact Posterior.conditioned.tower S hS y (region_mono hu) σ h
  boundary := by
    intro V σ τ h f A hf hd
    exact Posterior.conditioned_local S hS y (boundary c L V) (agree_boundary c L h)
      (fun u => (hlocal u).dichotomy c V) hf (uses_iff.mp hd)
  score := s.score
  managed := s.managed
  positive := s.positive
  known := s.known
  probe := s.probe

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
