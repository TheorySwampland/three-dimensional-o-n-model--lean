module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Sheet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Ratio

/-! A cluster law has at least one visit on the selected mesh. Otherwise
the absence of fast visits would force convergence of the whole mesh
to this law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Critical NonGaussian Filter MeasureTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {Q : FieldLaw 2} {H : ℝ → ℝ} {s₀ ℓ β : ℝ}

theorem exists_probe_visit
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hs : 0 ≤ s₀) (hℓ : 0 < ℓ) (hβ : 0 < β)
    (hH : Speed.Envelope H ℓ)
    (hv : ∀ i, Speed.Bound H β (measurement ν S p i ∘ Speed.spacing)) :
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (Speed.mesh s₀ ℓ (σ j))) Q := by
  by_contra he
  have hl := select_of_slow_visit hν hS hp hQ hs hℓ hβ hH hv
    (fun σ ht hq => (he ⟨σ, ht, hq⟩).elim)
  have hm := Speed.vanishing_mesh s₀ hℓ
  exact he ⟨id, tendsto_id, probe_limit_of_tendsto hν hS hp hm
    (hl.1.1.comp (Ratio.tendsto_atBot_of_vanishing hm))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
