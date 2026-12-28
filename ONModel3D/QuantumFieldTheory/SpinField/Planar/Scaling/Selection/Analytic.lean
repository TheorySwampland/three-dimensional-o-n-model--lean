module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Countable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift.Analytic

/-! Finite-dimensional selection with no bound on the multiplicity of the
neutral magnetic modes. Drift is needed only along actual visits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Critical NonGaussian Filter MeasureTheory UniqueCFT.Rigidity
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {H : ℝ → ℝ} {β s₀ ℓ : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E} {x : ℕ → E}

/-- The chart, force and step are fixed. Constants comparing the speed
to the chart displacement may depend on the sequence of visits. -/
theorem select_of_analytic_drift
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hs : 0 ≤ s₀) (hℓ : 0 < ℓ) (hβ : 0 < β)
    (hH : Speed.Envelope H ℓ)
    (hv : ∀ i, Speed.Bound H β (measurement ν S p i ∘ Speed.spacing))
    (h : Relative G f) (hf : AnalyticAt ℝ f 0)
    (hstep : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (Speed.mesh s₀ ℓ (σ j))) Q →
      ∃ c > (0 : ℝ), ∃ b : ℝ, Drift (map σ atTop) x
        (Speed.cost H β s₀ ℓ) (Speed.error β ∘ Speed.time s₀ ℓ) f c b) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} ∧
      ∃ t₁, IntegrableOn H (Set.Ioi t₁) := by
  obtain ⟨c, hc, b, hb, hd⟩ := Drift.of_probe_visits hν hS hp
    (Speed.vanishing_mesh s₀ hℓ) hstep
  obtain ⟨U, δ, a, A, hδ, hδ', ha, hA, hg⟩ := gain_of_analytic h hf hc hb
  exact select_of_gain hν hS hp hQ hs hℓ hβ hH hv ha hA hδ hδ' (hg hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
