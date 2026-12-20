module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Threshold
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ContinuousDiagram

/-! The half-integer sampling criterion at the original critical point,
prism/sampling.md, lines 1–16 and 102–113. The bound for the finite
cross ratio is a sufficient hypothesis on a specified section. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open PhaseDiagram Spectrum

variable {N : ℕ+} {β : ℝ} {k : Fin 3} {L : ℕ → ℕ}

theorem tendsto_of_secant (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hr : Rate N hβ.le k L) (τ : ℕ → SpinConfiguration N) :
    Tendsto (fun n => volumeLaw β (box (L n)) 0 (τ (L n))) atTop (𝓝 (isotropicState N β)) :=
  hr.tendsto hβ (fun _ ht hg => stationary_eq_isotropic_of_zero hβ hz ht hg) τ

theorem free_of_secant (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hr : Rate N hβ.le k id) : IsFreeBoundaryState β (isotropicState N β) :=
  hr.free hβ (fun _ ht hg => stationary_eq_isotropic_of_zero hβ hz ht hg)

theorem critical_free_of_secant (hN : 2 ≤ N.val)
    (hr : Rate N (criticalBeta_pos N).le k id) :
    IsFreeBoundaryState (criticalBeta N) (isotropicState N (criticalBeta N)) :=
  free_of_secant (criticalBeta_pos N) (zero_at_critical_of_two_le hN) hr

theorem exists_unique_critical_free_state_of_secant (hN : 2 ≤ N.val)
    (hr : Rate N (criticalBeta_pos N).le k id) :
    ∃! ρ : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState (criticalBeta N) ρ :=
  let h := critical_free_of_secant hN hr
  ⟨_,h,fun _ hρ => free_unique hρ h⟩

theorem exists_unique_critical_free_state_of_cross (hN : 2 ≤ N.val)
    (ht : Tendsto (fun l => cubeCross N (criticalBeta_pos N).le k l / (l : ℝ) -
      2 * Real.log (l : ℝ)) atTop atBot) :
    ∃! ρ : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState (criticalBeta N) ρ :=
  exists_unique_critical_free_state_of_secant hN (rate_of_cross ht)

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
