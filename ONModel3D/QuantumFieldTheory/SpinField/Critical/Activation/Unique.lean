module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Covariance

/-! Projection uniqueness at zero spontaneous magnetization.
The finite graph inputs are supplied by the weighted two-coordinate
comparison on the disc. No uniqueness or purity of a Gibbs state is
required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Charge (Disc Residual spinProj)

variable {N : ℕ+} {i j : Fin N}

variable {β : ℝ} {μ ν μ' ν' : ProbabilityMeasure (SpinConfiguration N)}
  {C D : ℝ≥0}

theorem finitePairs (h : i ≠ j) (hβ : 0 < β) : FinitePairs β i j :=
  fun q => ⟨Charge.transverse_nonneg h hβ.le q,Charge.chargeCov_bound h hβ.le q⟩

theorem hasPressure (h : i ≠ j) (hβ : 0 < β) (e : Residual i j) (k : ℕ) :
    HasPressure β e k :=
  FinitePairs.pressure (finitePairs h hβ) e k

theorem stable (hN : 3 ≤ N.val) (h : i ≠ j) (hβ : 0 < β)
    (hm : spontaneousMagnetization N β = 0)
    (k : ℕ) (p : Fin k → Slot i j) (b : Fin k → Bool) : Stable β (window p b) :=
  FinitePairs.stable (finitePairs h hβ) hN hm k p b

theorem projected_eq (hN : 3 ≤ N.val) (h : i ≠ j) (hβ : 0 < β)
    (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (ht' : IsTranslationInvariant ν) (hg' : IsGibbsState β ν)
    (hμ : IsGibbsState β μ') (hν : IsGibbsState β ν')
    (hc : μ'.toMeasure ≤ C • μ.toMeasure) (hd : ν'.toMeasure ≤ D • ν.toMeasure) :
    μ'.toMeasure.map (pr i j) = ν'.toMeasure.map (pr i j) :=
  FinitePairs.map_pr_eq (finitePairs h hβ) hN hm ht hg ht' hg' hμ hν hc hd

theorem stationary_projected_eq (hN : 3 ≤ N.val) (h : i ≠ j) (hβ : 0 < β)
    (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (ht' : IsTranslationInvariant ν) (hg' : IsGibbsState β ν) :
    μ.toMeasure.map (pr i j) = ν.toMeasure.map (pr i j) :=
  FinitePairs.stationary (finitePairs h hβ) hN hm ht hg ht' hg'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
