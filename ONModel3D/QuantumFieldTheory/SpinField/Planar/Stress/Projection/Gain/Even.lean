module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin

/-!
# Strictly faster than inverse distance for internal scalar probes

The one-ended and two-ended angular estimates give twice the
one-ended exponent for bounded tests. An iteration in the initial
radius extends every smaller exponent to the free prediction norm.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open WallGate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {σ C K p : ℝ}

theorem evenGain_of_power (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hσ : 1/2 < σ) (hC : 0 < C) (hK : 0 < K)
    (ho : Thin.PowerOne σ C K) (hc : Thin.PowerCross σ C K)
    (hp : 0 < p) (hp' : 1+p < 2*σ) :
    ∃ A : ℝ, 0 < A ∧ EvenGain ν p A := by
  obtain ⟨U, hU, h⟩ := Even.evenBounded_of_power hν ho hc (by linarith only [hσ]) hC hK hp'.le
  exact h.gain_of_power hν ht hp hU ho hp'

theorem evenGain (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ EvenGain ν ε C := by
  obtain ⟨σ, C, K, hσ, hC, hK, ho, hc⟩ := Thin.power ht
  have hp : 0 < σ - 1/2 := sub_pos.mpr hσ
  obtain ⟨A, hA, h⟩ := evenGain_of_power hν ht hσ hC hK ho hc hp (by linarith)
  exact ⟨_, _, hp, hA, h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
