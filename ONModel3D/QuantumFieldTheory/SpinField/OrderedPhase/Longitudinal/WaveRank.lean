module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ThirdTilt
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisCoefficient
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SignalContinuity
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.MomentTrace
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.InclinedRecurrence

/-! The rank obstruction for the actual two maps on cubics. The proportionality
constant may vary with the tilt. The two recurrences are incompatible on an
open interval. See longitudinal-zero/proof.md, lines 114–161. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Longitudinal

open PolynomialField

variable {N : ℕ+} {β : ℝ} {x y z : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)}

open Set

theorem HasWave.inclined_dependent (hw : HasWave (encode N) ν W)
    (hν : Face.IsMaximal β x ν) (hN : 5 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y)
    (c d : ℝ) (hcd : c^2+d^2=1) (hd : 0<d) (a : Fin 4 → ℝ) :
    ¬ LinearIndependent ℝ ![signalMap W (observedAxis x y c d) a,
      companionMap ν W (degree_observedAxis x y c d).isPolynomial.continuous
        (degree_otherAxis x y c d).isPolynomial.continuous a] := by
  obtain ⟨z,hzx,hzy,_⟩ := exists_unused_axis (by omega) x y x
  refine signal_dependent ν W _ _ ?_ a
  intro b hb
  rw [companionMap_apply,signalMap_apply]
  exact hw.cubic_observation hν hN hβ hm hxy hzx.symm hzy.symm hcd hd hb
    (hw.axisCubic_span hν hN hβ hm hxy hzx.symm hzy.symm c d b)

theorem trace_coefficients (hν : Face.IsMaximal β x ν) (hN : 4 ≤ N.val)
    (hβ : 0 < β) (hxy : x ≠ y) :
    let X := axisValue x
    let Y := axisValue y
    let m := spontaneousMagnetization N β
    let a₂ := axisMean ν (X^2 - Y^2)
    let a₃ := axisMean ν (X^3) - 3 * axisMean ν (X * Y^2)
    let b := axisMean ν (X * Y^2)
    let e := axisMean ν (X^2 * Y^2) - axisMean ν (Y^4)/3
    let a₄ := axisMean ν (X^4) - 6 * axisMean ν (X^2 * Y^2) + axisMean ν (Y^4)
    m - a₃ = ((N.val : ℝ)+2)*b ∧ a₂ - a₄ = ((N.val : ℝ)+4)*e := by
  obtain ⟨h₁,h₂,h₃⟩ := moment_trace hν hN hβ hxy
  exact sphere_coefficient_identities h₁ h₂ h₃
    (axisMean_sub ν ((degree_axisValue x).isPolynomial.continuous.pow 2)
      ((degree_axisValue y).isPolynomial.continuous.pow 2)) rfl rfl rfl

private theorem tilt_unit {c : ℝ} (hc : c ∈ Ioo (-1:ℝ) 1) :
    c^2 + (Real.sqrt (1-c^2))^2 = 1 ∧ 0 < Real.sqrt (1-c^2) := by
  have hp : 0 < 1-c^2 := by nlinarith [mul_pos (sub_pos.mpr hc.1) (sub_pos.mpr hc.2)]
  exact ⟨by rw [Real.sq_sqrt hp.le,add_sub_cancel],Real.sqrt_pos.mpr hp⟩

theorem HasWave.signal_rank (hw : HasWave (encode N) ν W)
    (hν : Face.IsMaximal β x ν) (hN : 5 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y)
    (c : ℝ) (hc : c ∈ Ioo (-1:ℝ) 1) (a b : Fin 4 → ℝ) :
    let S := signalMap W (observedAxis x y c (Real.sqrt (1-c^2)))
    ¬ LinearIndependent ℝ ![S a,S b] := by
  let D (r : ℝ) := Real.sqrt (1-r^2)
  let S (r : ℝ) := signalMap W (observedAxis x y r (D r))
  let T (r : ℝ) := companionMap ν W (degree_observedAxis x y r (D r)).isPolynomial.continuous
    (degree_otherAxis x y r (D r)).isPolynomial.continuous
  obtain ⟨ha₂,ham⟩ := axisMoment_bounds hν hN hβ hm hxy
  have h9 := trace_coefficients hν (by omega) hβ hxy
  dsimp only at h9
  refine not_linearIndependent_of_recurrence S T
    (fun u => (continuous_signalMap W x y u).continuousOn) ?_ hm ha₂ ham ?_ h9 c hc a b
  · intro r hr
    exact hw.inclined_dependent hν hN hβ hm hxy r (D r) (tilt_unit hr).1 (tilt_unit hr).2
  · intro r hr γ hγ
    exact hw.inclined_recurrence hν hN hβ hm hxy (tilt_unit hr).1 (tilt_unit hr).2 γ hγ

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
