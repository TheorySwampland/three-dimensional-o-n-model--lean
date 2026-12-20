module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisReading
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CellPrediction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Basic

/-! Means on the maximal face and the ratio in longitudinal-zero/short.md,
lines 32–48. Linearity in the observed reading holds for every denominator.
The centering identity uses a nonzero mean in the companion direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β : ℝ} {x y : Fin N} {F G V P Q : Spin N → ℝ}

section Mean

variable (ν : ProbabilityMeasure (SpinConfiguration N))

private theorem integrable_axisValue_at_origin (hF : Continuous F) :
    Integrable (fun σ => F (σ 0)) ν.toMeasure :=
  (hF.comp (continuous_apply 0)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem axisMean_add (hF : Continuous F) (hG : Continuous G) :
    axisMean ν (F + G) = axisMean ν F + axisMean ν G :=
  integral_add (integrable_axisValue_at_origin ν hF) (integrable_axisValue_at_origin ν hG)

theorem axisMean_sub (hF : Continuous F) (hG : Continuous G) :
    axisMean ν (F - G) = axisMean ν F - axisMean ν G :=
  integral_sub (integrable_axisValue_at_origin ν hF) (integrable_axisValue_at_origin ν hG)

theorem axisMean_smul (F : Spin N → ℝ) (c : ℝ) :
    axisMean ν (c • F) = c * axisMean ν F :=
  integral_const_mul (μ := ν.toMeasure) c (fun σ => F (σ 0))

theorem axisMean_const (c : ℝ) : axisMean ν (fun _ => c) = c := by
  rw [axisMean, integral_const, probReal_univ, one_smul]

theorem axisMean_axisValue (x : Fin N) :
    axisMean ν (axisValue x) = magnetization ν x :=
  (magnetization_apply ν x).symm

end Mean

section Face

variable {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem axisMean_first (hν : Face.IsMaximal β x ν) :
    axisMean ν (axisValue x) = spontaneousMagnetization N β :=
  (axisMean_axisValue ν x).trans hν.coordinate

theorem axisMean_other (hν : Face.IsMaximal β x ν) (hxy : x ≠ y) :
    axisMean ν (axisValue y) = 0 := by
  rw [axisMean_axisValue, hν.mean, PiLp.smul_apply, EuclideanSpace.single,
    PiLp.single_eq_of_ne _ hxy.symm, smul_zero]

theorem axisMean_observed (hν : Face.IsMaximal β x ν) (hxy : x ≠ y) (c d : ℝ) :
    axisMean ν (observedAxis x y c d) = c * spontaneousMagnetization N β := by
  change axisMean ν (c • axisValue x + d • axisValue y) = _
  rw [axisMean_add ν ((degree_axisValue x).isPolynomial.continuous.const_smul c)
    ((degree_axisValue y).isPolynomial.continuous.const_smul d), axisMean_smul, axisMean_smul,
    axisMean_first hν, axisMean_other hν hxy, mul_zero, add_zero]

theorem axisMean_companion (hν : Face.IsMaximal β x ν) (hxy : x ≠ y) (c d : ℝ) :
    axisMean ν (otherAxis x y c d) = d * spontaneousMagnetization N β := by
  change axisMean ν (d • axisValue x - c • axisValue y) = _
  rw [axisMean_sub ν ((degree_axisValue x).isPolynomial.continuous.const_smul d)
    ((degree_axisValue y).isPolynomial.continuous.const_smul c), axisMean_smul, axisMean_smul,
    axisMean_first hν, axisMean_other hν hxy, mul_zero, sub_zero]

end Face

variable (ν : ProbabilityMeasure (SpinConfiguration N))

def readingRatio (V P : Spin N → ℝ) : ℝ := axisMean ν (V * P) / axisMean ν V

theorem axisMean_weightedProduct (hV : Continuous V) (hP : Continuous P)
    (hm : axisMean ν V ≠ 0) :
    axisMean ν (Sparse.weightedProduct P V (readingRatio ν V P)) = 0 := by
  have hw (c : ℝ) : Sparse.weightedProduct P V c = V * P - c • V := by
    funext s
    simp only [Sparse.weightedProduct, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
      mul_sub, mul_comm (V s) c]
  rw [hw, axisMean_sub ν (hV.mul hP) (hV.const_smul _), axisMean_smul, readingRatio,
    div_mul_cancel₀ _ hm, sub_self]

theorem readingRatio_add (hV : Continuous V) (hP : Continuous P) (hQ : Continuous Q) :
    readingRatio ν V (P + Q) = readingRatio ν V P + readingRatio ν V Q := by
  rw [readingRatio, mul_add, axisMean_add ν (hV.mul hP) (hV.mul hQ), add_div]
  rfl

theorem readingRatio_smul (V P : Spin N → ℝ) (c : ℝ) :
    readingRatio ν V (c • P) = c * readingRatio ν V P := by
  rw [readingRatio, mul_smul_comm, axisMean_smul, mul_div_assoc]
  rfl

theorem readingRatio_one (hm : axisMean ν V ≠ 0) : readingRatio ν V 1 = 1 := by
  rw [readingRatio, mul_one, div_self hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
