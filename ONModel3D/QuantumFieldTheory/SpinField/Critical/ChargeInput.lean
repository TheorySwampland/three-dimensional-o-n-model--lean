module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeEstimate
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CriticalState

/-! Combine the real pressure and the off-diagonal estimates on the
same periodic approximation. The thermodynamic limit may also be
taken along a subnet and at varying temperatures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

structure ReflectedSpinInput (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  critical : IsCriticalSpinState ν
  positive : HasPositiveSpinMoments ν
  reflected : IsReflectionPositiveState ν.toMeasure
  pressure : HasComponentPressure ν
  source : ∃ i : Fin N, LatticeSourceEstimate ν i

theorem periodic_charge_bounds {α : Type} {L : Filter α} [L.NeBot]
    {T : α → Type} [∀ k, AddCommGroup (T k)] [∀ k, Fintype (T k)]
    {π : ∀ k, Site →+ T k} {β : α → ℝ} (h : i ≠ j)
    (hb : ∀ᶠ k in L, 0 ≤ β k)
    (ht : Tendsto (fun k => torusState N (β k) (π k)) L (𝓝 ν))
    (hc : ∀ᶠ k in L, Charge.HasPairBound (torusLaw N (β k) (π k)) i j) :
    HasPositiveSpinMoments ν ∧ HasComponentPressure ν ∧ LatticeSourceEstimate ν i := by
  refine ⟨positive_of_tendsto ht (hb.mono fun k hk => positive_torus N hk (π k)),
    componentPressure_of_tendsto ht ?_,latticeSourceEstimate_of_tendsto ht ?_⟩
  · intro r S c
    filter_upwards [hb,hc] with k hk hp
    simpa only [weightedSpin_apply] using pressure_of_torus_pair hk (π k) hp r S c
  · filter_upwards [hb,hc] with k hk hp
    exact (hp.finiteSourceEstimate h hk).periodLaw (π k)

theorem reflectedSpinInput_of_periodic {α : Type} {L : Filter α} [L.NeBot]
    {T : α → Type} [∀ k, AddCommGroup (T k)] [∀ k, Fintype (T k)]
    {π : ∀ k, Site →+ T k} {β : α → ℝ}
    (hν : IsCriticalSpinState ν) (hr : IsReflectionPositiveState ν.toMeasure) (h : i ≠ j)
    (hb : ∀ᶠ k in L, 0 ≤ β k)
    (ht : Tendsto (fun k => torusState N (β k) (π k)) L (𝓝 ν))
    (hc : ∀ᶠ k in L, Charge.HasPairBound (torusLaw N (β k) (π k)) i j) :
    ReflectedSpinInput ν := by
  obtain ⟨hp,he,hs⟩ := periodic_charge_bounds h hb ht hc
  exact ⟨hν,hp,hr,he,i,hs⟩

theorem reflectedSpinInput_of_isotropic (hu : UniqueIsotropic N (criticalBeta N))
    (hp : IsPureGibbsState (criticalBeta N) (isotropicState N (criticalBeta N)))
    (h : i ≠ j) (hc : ∀ᶠ k in atTop,
      Charge.HasPairBound (torusLaw N (criticalBeta N) (dyadicProjection k)) i j) :
    ReflectedSpinInput (isotropicState N (criticalBeta N)) := by
  obtain ⟨hν,_,hr⟩ := criticalState_of_isotropic hu hp
  have ht := hu.tendsto_torus (l := atTop) (p := dyadicProjection)
    (tendsto_const_nhds (x := criticalBeta N)) eventually_injOn_dyadic
  exact reflectedSpinInput_of_periodic hν hr h (Eventually.of_forall fun _ => hν.1.le) ht hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
