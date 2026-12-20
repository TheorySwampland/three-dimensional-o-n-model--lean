module

public import ONModel3D.StatisticalMechanics.LayerBridge.Gate
public import ONModel3D.StatisticalMechanics.LayerBridge.Ratio
import Mathlib.Tactic.Linarith

/-! Comparison with the true finite-section marginal, used in
ising-ii/lateral.md, lines 68–74. Only the two ends and the rim of
each row are discarded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Filter MeasureTheory
open scoped Topology

open Prism LayerChain

variable {N : ℕ+} (D : Stack N) (hβ : 0 ≤ D.β)

theorem log_free_lower (n : ℕ) (J : Finset Site)
    (hJ : neighborhood (column D.k D.B D.bottom n) ⊆ column D.k D.B D.bottom n ∪ J)
    (σ : SpinConfiguration N) :
    let V := column D.k D.B D.bottom n
    (spin N D.B hβ).pressure n - 12 * |D.β| * J.card ≤
      Real.log (freeWeight D.β V σ) -
      Real.log (windowDensity N V (D.β,D.μ) (fun i => σ i.val)) := by
  let V := column D.k D.B D.bottom n
  let η : Pattern N V := fun i => σ i.val
  have h := Real.log_le_log (windowDensity_pos _ _ η) (windowDensity_le_free D.β hJ D.μ η)
  rw [← partition_eq N hβ D.flat D.bottom n,Real.log_mul (Real.exp_pos _).ne'
    (div_pos (show 0 < weight D.β V 0 η from Real.exp_pos _) ((spin N D.B hβ).partition_pos n)).ne',
    Real.log_exp,Real.log_div (show 0 < weight D.β V 0 η from Real.exp_pos _).ne'
      ((spin N D.B hβ).partition_pos _).ne'] at h
  change (spin N D.B hβ).pressure n - 12 * |D.β| * J.card ≤
    Real.log (weight D.β V 0 η) - Real.log (windowDensity N V (D.β,D.μ) η)
  unfold Transfer.pressure
  linarith only [h]

theorem mean_log_free_lower (n : ℕ) (J : Finset Site)
    (hJ : neighborhood (column D.k D.B D.bottom n) ⊆ column D.k D.B D.bottom n ∪ J) :
    let V := column D.k D.B D.bottom n
    (spin N D.B hβ).pressure n - 12 * |D.β| * J.card ≤
      (∫ σ, Real.log (freeWeight D.β V σ) ∂D.μ.toMeasure) -
      ∫ σ, Real.log (windowDensity N V (D.β,D.μ) (fun i => σ i.val)) ∂D.μ.toMeasure := by
  let V := column D.k D.B D.bottom n
  have hf : Continuous (fun σ : SpinConfiguration N => Real.log (freeWeight D.β V σ)) :=
    (continuous_freeWeight _ _).log fun σ => (freeWeight_pos _ _ σ).ne'
  have hw : Continuous (fun σ : SpinConfiguration N =>
      Real.log (windowDensity N V (D.β,D.μ) (fun i => σ i.val))) :=
    ((windowDensity N V (D.β,D.μ)).continuous.log (fun η =>
      (windowDensity_pos _ _ η).ne')).comp (continuous_pi fun i => continuous_apply i.val)
  have hi := hf.integrable_of_hasCompactSupport (μ := D.μ.toMeasure) (.of_compactSpace _)
  have hj := hw.integrable_of_hasCompactSupport (μ := D.μ.toMeasure) (.of_compactSpace _)
  dsimp only
  rw [← integral_sub hi hj]
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (integrable_const _) (hi.sub' hj) (log_free_lower D hβ n J hJ)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
