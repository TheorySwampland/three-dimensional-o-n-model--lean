module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.LinearMoment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.OddReading
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Collapse
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RotationMomentLow
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RotationMomentHigh

/-! The pointwise recurrence (8) of longitudinal-zero/proof.md, lines 124–152.
Reflection eliminates all mixed moments with an odd transverse degree.
The degree-one identity fixes the common ratio in degrees two and three. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram PolynomialField

variable {N : ℕ+} {β c d : ℝ} {x y : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)}

private theorem odd_moment_zero {E : (Spin N → ℝ) →ₗ[ℝ] ℝ}
    (hν : Face.IsMaximal β x ν) (hN : 3 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y)
    (hE : ∀ F, Continuous F → E F = axisMean ν F) (p q : ℕ) (hq : Odd q) :
    E (axisValue x ^ p * axisValue y ^ q) = 0 := by
  rw [hE _ (((degree_axisValue x).isPolynomial.continuous.pow p).mul
    ((degree_axisValue y).isPolynomial.continuous.pow q))]
  apply axisMean_zero_of_odd hν hN hβ hxy
  intro s
  simp only [Pi.mul_apply, Pi.pow_apply, axisValue_flip_other hxy, axisValue_flip_self,
    hq.neg_pow, mul_neg]

theorem HasWave.inclined_recurrence (hw : HasWave (encode N) ν W)
    (hν : Face.IsMaximal β x ν) (hN : 5 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y) (hcd : c^2 + d^2 = 1)
    (hd : 0 < d) (γ : ℝ)
    (hγ : companionMap ν W (degree_observedAxis x y c d).isPolynomial.continuous
      (degree_otherAxis x y c d).isPolynomial.continuous =
        γ • signalMap W (observedAxis x y c d)) :
    let X := axisValue x
    let Y := axisValue y
    let m := spontaneousMagnetization N β
    let a₂ := axisMean ν (X^2 - Y^2)
    let a₃ := axisMean ν (X^3) - 3 * axisMean ν (X * Y^2)
    let b := axisMean ν (X * Y^2)
    let e := axisMean ν (X^2 * Y^2) - axisMean ν (Y^4)/3
    let a₄ := axisMean ν (X^4) - 6 * axisMean ν (X^2 * Y^2) + axisMean ν (Y^4)
    (6 * a₃ * c) / 3 = a₂ / m * (2 * a₂ * c) ∧
      (12 * a₄ * c^2 + 12 * e) / 4 = a₂ / m * (3 * a₃ * c^2 + 3 * b) := by
  let X := axisValue x
  let Y := axisValue y
  have hN₃ : 3 ≤ N.val := le_trans (by decide) hN
  obtain ⟨E, hE⟩ := exists_axisMean_extension ν
  have hx : Continuous X := (degree_axisValue x).isPolynomial.continuous
  have hy : Continuous Y := (degree_axisValue y).isPolynomial.continuous
  have hX : E X = spontaneousMagnetization N β := (hE _ hx).trans (axisMean_first hν)
  have hY : E Y = 0 := (hE _ hy).trans (axisMean_other hν hxy)
  have ho := odd_moment_zero hν hN₃ hβ hxy hE
  have hXY : E (X * Y) = 0 := by simpa only [pow_one] using ho 1 1 ⟨0, rfl⟩
  have hXXY : E (X^2 * Y) = 0 := by simpa only [pow_one] using ho 2 1 ⟨0, rfl⟩
  have hYYY : E (Y^3) = 0 := by simpa only [pow_zero, one_mul] using ho 0 3 ⟨1, rfl⟩
  have hXXXY : E (X^3 * Y) = 0 := by simpa only [pow_one] using ho 3 1 ⟨0, rfl⟩
  have hXYYY : E (X * Y^3) = 0 := by simpa only [pow_one] using ho 1 3 ⟨1, rfl⟩
  have hW := hw.linear_moment_ward hν hN₃ hβ hm hxy hE c d hd γ hγ
  dsimp only
  rw [← hE _ ((hx.pow 2).sub (hy.pow 2)), ← hE _ (hx.pow 3), ← hE _ (hx.mul (hy.pow 2)),
    ← hE _ (hx.pow 4), ← hE _ ((hx.pow 2).mul (hy.pow 2)), ← hE _ (hy.pow 4)]
  refine recurrence_of_rotation (γ := γ) hm hd ?_ ?_ ?_
  · obtain ⟨hl, hr⟩ := rotation_moment_one E X Y hcd hd hY hXY
    rw [← hl, ← hX, ← hr]
    simpa [X, Y] using hW 1
  · obtain ⟨hl, hr⟩ := rotation_moment_two E X Y hcd hd hXY hXXY hYYY
    rw [← hl, ← hr]
    simpa [X, Y] using hW 2
  · obtain ⟨hl, hr⟩ := rotation_moment_three E X Y hcd hd hXXY hYYY hXXXY hXYYY
    rw [← hl, ← hr]
    simpa [X, Y] using hW 3

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
