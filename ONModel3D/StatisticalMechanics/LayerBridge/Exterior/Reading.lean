module

public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Tower
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Conditional
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Difference

/-! Pass a bound on the energy of the updated means to conditional
single-site readings, os/vector/surface.md, lines 107–120, equation (8). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open MeasureTheory Filter PhaseDiagram XY.Current
open QuantumFieldTheory.SpinField.Critical.Tail.Joining

variable {N : ℕ+} {β : ℝ} {B Ω : Finset Site}
    {μ : ProbabilityMeasure (SpinConfiguration N)} {Q : Spin N → ℝ}

theorem condExp_energy_le (hg : IsGibbsState β μ) {m : MeasurableSpace (SpinConfiguration N)}
    (hm : m ≤ outside N Ω) (hQ : Continuous Q) {A : ℝ}
    (h : ∀ σ, energy B (mean (updateLaw β Ω σ) Q) ≤ A) :
    letI : MeasurableSpace (SpinConfiguration N) := MeasurableSpace.pi
    ∀ᵐ σ ∂μ.toMeasure, energy B (fun x => μ.toMeasure[⇑(atSite hQ x) | m] σ) ≤ A := by
  let : MeasurableSpace (SpinConfiguration N) := MeasurableSpace.pi
  let f (e : LatticeBond) (σ : SpinConfiguration N) :=
    (∫ τ, atSite hQ e.1 τ ∂(updateLaw β Ω σ).toMeasure) -
      ∫ τ, atSite hQ (target e) τ ∂(updateLaw β Ω σ).toMeasure
  have hc (e) : Continuous (f e) := by
    simp only [f, integral_updateLaw]
    exact (continuous_resample β Ω _).sub (continuous_resample β Ω _)
  have he : ∀ᵐ σ ∂μ.toMeasure, ∀ e ∈ internalBonds B,
      μ.toMeasure[f e | m] σ = μ.toMeasure[⇑(atSite hQ e.1) | m] σ -
        μ.toMeasure[⇑(atSite hQ (target e)) | m] σ := by
    exact (eventually_all_finset _).mpr fun e _ =>
      condExp_update_sub hg hm (atSite hQ e.1) (atSite hQ (target e))
  have hu := condExp_sum_sq_le (μ := μ.toMeasure) (hm.trans (outside_le N Ω))
    (internalBonds B) hc (A := A) h
  filter_upwards [he, hu] with σ hσ hle
  exact (Finset.sum_congr rfl fun e he => congrArg (· ^ 2) (hσ e he).symm).trans_le hle

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
