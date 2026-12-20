module

public import ONModel3D.StatisticalMechanics.Prism.Stationary
public import ONModel3D.StatisticalMechanics.Prism.Budget
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ContinuousDiagram

/-! Entropy criterion at the original critical point. This leaves exactly the
specified central loss in ising-ii/prism/bridge.md, last paragraph, as the
input for this route to the fixed-center limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open PhaseDiagram

variable {N : ℕ+} {β : ℝ} {k : Fin 3}

theorem free_of_middle_of_zero (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hd : Tendsto (middle N hβ.le k) atTop (𝓝 0)) :
    IsFreeBoundaryState β (isotropicState N β) :=
  free_of_middle hβ (fun _ ht hg => stationary_eq_isotropic_of_zero hβ hz ht hg) hd

theorem critical_free_of_middle (hN : 2 ≤ N.val)
    (hd : Tendsto (middle N (criticalBeta_pos N).le k) atTop (𝓝 0)) :
    IsFreeBoundaryState (criticalBeta N) (isotropicState N (criticalBeta N)) :=
  free_of_middle_of_zero (criticalBeta_pos N) (zero_at_critical_of_two_le hN) hd

theorem exists_unique_critical_free_state_of_middle (hN : 2 ≤ N.val)
    (hd : Tendsto (middle N (criticalBeta_pos N).le k) atTop (𝓝 0)) :
    ∃! ρ : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState (criticalBeta N) ρ :=
  let h := critical_free_of_middle hN hd
  ⟨_,h,fun _ hρ => free_unique hρ h⟩

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
