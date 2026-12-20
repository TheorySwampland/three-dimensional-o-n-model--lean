module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.LowerLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutThreshold

/-! The same lower-side cluster point inherits both kinds of source
estimates and the four-point cut inequality. At the threshold, uniqueness
in the invariant sector is invoked only under zero magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem DyadicPairBound.isotropic (hd : DyadicPairBound i j) (h : i ≠ j)
    {β : ℝ} (hb : 0 < β) (hu : UniqueIsotropic N β) :
    let ρ := isotropicState N β
    HasPositiveSpinMoments ρ ∧ HasComponentPressure ρ ∧ LatticeSourceEstimate ρ i ∧
      Cut.FourBound ρ i j := by
  have ht := hu.tendsto_torus (l := atTop) (p := dyadicProjection)
    (tendsto_const_nhds (x := β)) eventually_injOn_dyadic
  obtain ⟨hp,he,hs⟩ := periodic_charge_bounds h
    (Eventually.of_forall fun _ => hb.le) ht (hd β hb)
  exact ⟨hp,he,hs,Cut.fourBound_of_tendsto ht
    ((hd β hb).mono fun _ hk => Cut.fourBound_of_period h hb.le hk)⟩

namespace IsLowerLimit

theorem estimates (hν : IsLowerLimit ν) (hz : ZeroPhase N)
    (h : i ≠ j) (hd : DyadicPairBound i j) :
    HasPositiveSpinMoments ν ∧ HasComponentPressure ν ∧ LatticeSourceEstimate ν i ∧
      Cut.FourBound ν i j := by
  obtain ⟨γ,_,hl,hβ,ht⟩ := hν
  have hv : ∀ᶠ k in atTop, let ρ := isotropicState N (γ k)
      HasPositiveSpinMoments ρ ∧ HasComponentPressure ρ ∧ LatticeSourceEstimate ρ i ∧
        Cut.FourBound ρ i j := by
    filter_upwards [hβ.eventually (lt_mem_nhds (criticalBeta_pos N))] with k hk
    exact hd.isotropic h hk (hz.below hk (hl k)).1
  refine ⟨positive_of_tendsto ht (hv.mono fun _ hh => hh.1),componentPressure_of_tendsto ht ?_,
    latticeSourceEstimate_of_tendsto ht (hv.mono fun _ hh => hh.2.2.1),
    Cut.fourBound_of_tendsto ht (hv.mono fun _ hh => hh.2.2.2)⟩
  intro r S c
  filter_upwards [hv] with k hk
  simpa only [weightedSpin_apply] using hk.2.1 r S c

theorem growth (hν : IsLowerLimit ν) (hz : ZeroPhase N)
    (h : i ≠ j) (hd : DyadicPairBound i j) :
    ¬ Summable (spinTwoPoint ν) ∧ ∀ R : ℕ, (N:ℝ) / (12 * Real.exp 2 * criticalBeta N) * R ≤
      susceptibility ν R := by
  obtain ⟨ht,hg,ho⟩ := hν.spec
  obtain ⟨hp,he,_,hf⟩ := hν.estimates hz h hd
  have hb := criticalBeta_pos N
  have hn := Cut.critical_not_summable h hd (fun hm => (hz _ hb hm).1) ht hg ho hp he
  exact ⟨hn,(hf.cut ht hg (spinSymmetric_of_isotropic ho) h hp hb.le).linear hb hn⟩

theorem input (hν : IsLowerLimit ν) (hz : ZeroPhase N)
    (h : i ≠ j) (hd : DyadicPairBound i j) (hp : IsPureGibbsState (criticalBeta N) ν) :
    ReflectedSpinInput ν := by
  obtain ⟨ht,hg,ho⟩ := hν.spec
  obtain ⟨hn,he,hs,_⟩ := hν.estimates hz h hd
  exact ⟨⟨criticalBeta_pos N,ht,hg,hp,spinSymmetric_of_isotropic ho⟩,hn,
    hν.reflected hz,he,i,hs⟩

end IsLowerLimit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
