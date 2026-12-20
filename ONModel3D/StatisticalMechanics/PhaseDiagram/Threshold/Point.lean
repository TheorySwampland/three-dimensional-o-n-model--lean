module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.SpinTransfer
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.CorrelationDecay

/-! Uniform decay of the spin dot product in a reflected, internally
symmetric law, continuity/boundary.md, lines 17–35 and endpoint.md, lines 12–26. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open MeasureTheory ProbabilityTheory QuantumFieldTheory.SpinField
open Critical (spinSignal_local)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open OrderedPhase.Spectral (corr abs_corr_decay)

theorem point_bound {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : Critical.IsSpinSymmetric ν) (x : Site) :
    |spinTwoPoint ν x| ≤ 375 / (1 + dist x 0) := by
  let i : Fin N := ⟨0, N.pos⟩
  let A : C(Spin N, ℝ) := ⟨fun s => Real.sqrt (N : ℝ) * s.val i,
    ((EuclideanSpace.proj i).continuous.comp continuous_subtypeVal).const_mul _⟩
  have he (y : Site) : corr ν A y = spinTwoPoint ν y := by
    have h := hs.covariance_signal hr.stationary i y 0
    rw [covariance_comm, covariance_eq_sub (spinSignal_local ν i 0).memLp
      (spinSignal_local ν i y).memLp, hs.signal_centered, zero_mul, sub_zero, sub_zero] at h
    exact h
  simpa only [he, spinTwoPoint_zero, mul_one] using abs_corr_decay hr A (hs.signal_centered i 0) x

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
