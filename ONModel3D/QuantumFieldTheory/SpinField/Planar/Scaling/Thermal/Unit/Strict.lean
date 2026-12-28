module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Positive

/-! The positive heat covariance cannot have a plateau. Convexity would
then make the entire tail constant, in contradiction with decay. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit

open Filter MeasureTheory
open NonGaussian (betaChi)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem heatCov_drop_antitone (hν : IsFreeBoundaryState betaChi ν) :
    Antitone (fun n => heatCov ν n - heatCov ν (n+1)) := by
  rw [heatCov_pair hν]
  exact antitone_nat_of_succ_le ((Normal.axis 1).pair_convex
    (NonGaussian.Threshold.reflected hν).1 ((Set.finite_singleton _).insert _)
    bond_plane (bond_local ν 0))

theorem heatCov_strictAnti (hν : IsFreeBoundaryState betaChi ν) :
    StrictAnti (heatCov ν) := by
  have ht : Tendsto (heatCov ν) atTop (𝓝 0) := by
    have h := (p_summable hν).tendsto_atTop_zero.pow 2
    simpa only [p_sq hν, zero_pow (by decide : 2 ≠ 0)] using h
  refine strictAnti_nat_of_succ_lt fun n => ?_
  by_contra! h
  have hl : ∀ᶠ k in atTop, heatCov ν n ≤ heatCov ν k := by
    filter_upwards [eventually_ge_atTop n] with k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hs := heatCov_drop_antitone hν hk
      dsimp only at hs
      linarith only [h,ih,hs]
  exact (heatCov_pos hν n).not_ge (ge_of_tendsto ht hl)

theorem p_strictAnti (hν : IsFreeBoundaryState betaChi ν) : StrictAnti (p ν) :=
  fun _ _ h => Real.sqrt_lt_sqrt (heatCov_nonneg hν _) (heatCov_strictAnti hν h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit
