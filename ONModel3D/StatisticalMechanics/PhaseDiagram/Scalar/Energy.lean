module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Plus
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Free
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Pressure
import NonzeroQFT.PublishedInfrared

/-! Left continuity of the free bond energy and the comparison with
any stationary Gibbs state. See continuity/scalar-phase §6. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter MeasureTheory
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (freeSpinCorrelation tendsto_freeSpinCorrelation_from_below)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 1)}

private theorem free_pair_eq (hb : 0 ≤ β) (x : Site) :
    spinTwoPoint (free β) x = freeSpinCorrelation β x := by
  have hv : ConstructiveQFT.Model.Ising3D.ScalingLimit.IsFreeBoundaryState β
      (Ising.lawEquiv (free β)) := Ising.boolean_of_free (free_spec hb)
  rw [spinTwoPoint, hv.freeSpinCorrelation_eq hb x]
  symm
  refine Ising.integral_encoded _ (continuous_spin_inner 1 0 x) fun σ => ?_
  simp only [ConstructiveQFT.Model.Ising3D.ScalingLimit.spinValue, Ising.coordinate_decode,
    QFTModel.ONModel3D.Ising.inner_eq_mul]

theorem tendsto_free_pair_left (hb : 0 < β) (x : Site) :
    Tendsto (fun γ => spinTwoPoint (free γ) x) (𝓝[<] β) (𝓝 (spinTwoPoint (free β) x)) := by
  rw [free_pair_eq hb.le x, ← nhdsWithin_Ioo_eq_nhdsLT hb]
  refine (tendsto_freeSpinCorrelation_from_below β x).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact (free_pair_eq hγ.1.le x).symm

theorem tendsto_free_energy_left (hb : 0 < β) :
    Tendsto (fun γ => meanBondSum (free γ)) (𝓝[<] β) (𝓝 (meanBondSum (free β))) :=
  tendsto_finsetSum _ fun i _ => tendsto_free_pair_left hb (Pi.single i 1)

theorem free_le_meanBondSum (hb : 0 < β) (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) :
    meanBondSum (free β) ≤ meanBondSum ν := by
  apply le_of_tendsto (tendsto_free_energy_left hb)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hb)]
    with γ hγ hpos
  exact meanBondSum_mono hγ (free_stationary (le_of_lt hpos)) (free_gibbs (le_of_lt hpos)) ht hg

theorem mean_eq_of_free_plus (hb : 0 < β) (ht : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (hle : meanBondSum ν ≤ meanBondSum (plus β))
    (he : meanBondSum (free β) = meanBondSum (plus β)) :
    meanBondSum ν = meanBondSum (plus β) :=
  le_antisymm hle (he.symm.trans_le (free_le_meanBondSum hb ht hg))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
