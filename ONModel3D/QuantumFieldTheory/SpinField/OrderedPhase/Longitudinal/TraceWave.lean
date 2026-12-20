module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SphereTrace
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CubeRotation

/-! The transverse trace identities of longitudinal-zero/short.md, lines 17–28.
Equal transverse squares and the rotated cubic relation supply the coefficients
in the sphere identities for the polynomial wave. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram PolynomialField

variable {N : ℕ+} {x y z : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)}

theorem HasWave.square_trace (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 4 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y) :
    W (axisValue x ^ 2) + ((N.val : ℝ) - 1) • W (axisValue y ^ 2) = 0 := by
  refine axis_square_trace W hxy (hw.const 1) ?_
  intro a hxa
  by_cases hay : a = y
  · rw [hay]
  exact hw.equal_squares hν hN hβ hxa hxy hay

theorem HasWave.mixed_trace (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 4 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (k : ℕ) (hk : k ≤ 1) :
    W (axisValue x ^ k * axisValue z * axisValue y ^ 2) =
      (1 / ((N.val : ℝ) + 1)) •
        (W (axisValue x ^ k * axisValue z) - W (axisValue x ^ (k+2) * axisValue z)) := by
  refine axis_mixed_trace W hxy hxz hyz k ?_ (hw.cube_mixed hν hN hβ hxy hxz hyz k hk)
  intro a hxa hza
  by_cases hay : a = y
  · rw [hay]
  exact hw.equal_mixed_squares hν hN hβ hxa hxz hxy hza.symm hay hyz.symm k hk

theorem HasWave.cube_trace (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 4 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y) (k : ℕ) (hk : k ≤ 1) :
    W (axisValue x ^ k * axisValue y ^ 3) =
      (3 / ((N.val : ℝ) + 1)) •
        (W (axisValue x ^ k * axisValue y) - W (axisValue x ^ (k+2) * axisValue y)) := by
  obtain ⟨z, hzx, hzy, _⟩ := exists_unused_axis hN x y x
  rw [hw.cube_mixed hν hN hβ hzx.symm hxy hzy k hk,
    hw.mixed_trace hν hN hβ hzx.symm hxy hzy k hk, smul_smul, mul_one_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
