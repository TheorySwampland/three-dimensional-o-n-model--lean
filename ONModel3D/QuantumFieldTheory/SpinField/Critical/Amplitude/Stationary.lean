module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Average.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery.Equal

/-! Take a stationary average keeping only the one-point lower
constraints. Exchange symmetry makes those constraints equalities.
This is the last section of `continuity/resample.md`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Activation (pr)
open Replacement (Controlled)

variable {N : ℕ+} {i j : Fin N} {β : ℝ}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem saturated_of_stationary (h : i ≠ j) (hb : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    Saturated i j β μ := by
  obtain ⟨ρ,hρ⟩ := exists_aligned_cluster h ht hg
  obtain ⟨κ,htκ,hgκ,hκ⟩ := AlignedConstraints.exists_stationary hg hρ
  have hc := Controlled.of_stationary ht hg
  have ho := (Controlled.of_stationary htκ hgκ).isotropic hb hm
  apply saturated_of_lowerMean h hb hm hc
  intro x
  exact (hκ.lower x).trans_eq
    (square_integral_eq h ho (hc.isotropic hb hm) hκ.projected_eq x)

/-- The other law need only be an absolutely continuous Gibbs summand
of some stationary state, with the same projected marginal. -/
theorem eq_stationary_of_projection (h : i ≠ j) (hb : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) (hν : Controlled β ν)
    (hp : ν.toMeasure.map (pr i j) = μ.toMeasure.map (pr i j)) : ν = μ := by
  have hc := Controlled.of_stationary ht hg
  have hs := saturated_of_stationary h hb hm ht hg
  exact equal_of_saturated h hb hm hν hc
    (hs.transfer h (hc.isotropic hb hm) (hν.isotropic hb hm) hp.symm) hs hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
