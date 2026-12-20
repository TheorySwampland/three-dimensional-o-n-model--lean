module

public import ONModel3D.StatisticalMechanics.CenterKernel.Limit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ContinuousDiagram

/-! A sufficient transport criterion for the original fixed-center critical
free state. The small transport hypothesis remains an input. See
center-kernel/rigid.md (3) and latent.md, line 63. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {ω τ : ℕ → SpinConfiguration N} {k : Fin 3} {m : Mode}

theorem free_of_transport_of_zero (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hd : Tendsto (fun L => (Comparison.mk β k L m (ω L) (τ L)).rate) atTop (𝓝 0)) :
    IsFreeBoundaryState β (isotropicState N β) :=
  free_of_transport hβ (fun _ ht hg => stationary_eq_isotropic_of_zero hβ hz ht hg) hd

theorem critical_free_of_transport (hN : 2 ≤ N.val)
    (hd : Tendsto (fun L => (Comparison.mk (criticalBeta N) k L m (ω L) (τ L)).rate)
      atTop (𝓝 0)) :
    IsFreeBoundaryState (criticalBeta N) (isotropicState N (criticalBeta N)) :=
  free_of_transport_of_zero (criticalBeta_pos N) (zero_at_critical_of_two_le hN) hd

theorem exists_unique_critical_free_state_of_transport (hN : 2 ≤ N.val)
    (hd : Tendsto (fun L => (Comparison.mk (criticalBeta N) k L m (ω L) (τ L)).rate)
      atTop (𝓝 0)) :
    ∃! ρ : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState (criticalBeta N) ρ :=
  let h := critical_free_of_transport hN hd
  ⟨_, h, fun _ hρ => free_unique hρ h⟩

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
