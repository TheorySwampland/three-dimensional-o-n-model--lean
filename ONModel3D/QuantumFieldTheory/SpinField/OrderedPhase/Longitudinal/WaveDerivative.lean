module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WaveWard
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisDerivative
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisMean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Unique

/-! The rotation functional in longitudinal-zero/short.md, lines 9, 47–48
and 83–85. The Ward bound makes a derivative mean independent of the
representative. It recovers the coefficient along a nonzero transverse axis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram PolynomialField

variable {N : ℕ+} {β c : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)} {x y : Fin N}
    {F G F' G' : Spin N → ℝ}

theorem HasWave.derivative_eq_smul (hw : HasWave (encode N) ν W)
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β) (hF : DegreeLE 4 F) (hG : DegreeLE 4 G)
    (hxy : x ≠ y) (hF' : RotationDerivative (axisGenerator x y) F F')
    (hG' : RotationDerivative (axisGenerator x y) G G') (hs : W F = c • W G) :
    axisMean ν F' = c * axisMean ν G' := by
  have hz : W (F - c • G) = 0 := by rw [map_sub, map_smul, hs, sub_self]
  have hm := hw.derivative_zero he hβ (hF.sub (hG.smul c)) (axisGenerator_norm hxy)
    (hF'.sub (hG'.smul c)) hz
  change axisMean ν (F' - c • G') = 0 at hm
  rw [axisMean_sub ν hF'.continuous_deriv (hG'.continuous_deriv.const_smul c),
    axisMean_smul] at hm
  exact sub_eq_zero.mp hm

theorem HasWave.axis_ne_zero (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 3 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y) :
    W (axisValue y) ≠ 0 := by
  intro hz
  have he := ergodic_of_pure hν.stationary (hν.pure hN hβ)
  have h₀ := hw.derivative_zero he hβ ((degree_axisValue y).mono (by decide))
    (axisGenerator_norm hxy) (axisDerivative_second hxy) hz
  exact hm.ne' ((axisMean_first hν).symm.trans h₀)

theorem HasWave.eq_smul_of_span (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 3 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y)
    (hF : DegreeLE 4 F) (hF' : RotationDerivative (axisGenerator x y) F F')
    (hs : W F ∈ Submodule.span ℝ {W (axisValue y)}) :
    W F = (axisMean ν F' / spontaneousMagnetization N β) • W (axisValue y) := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hs
  have he := ergodic_of_pure hν.stationary (hν.pure hN hβ)
  have hd := hw.derivative_eq_smul he hβ hF ((degree_axisValue y).mono (by decide)) hxy
    hF' (axisDerivative_second hxy) ha.symm
  rw [hd, axisMean_first hν, mul_div_cancel_right₀ _ hm.ne', ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
