module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RecordMap
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WaveDerivative
import Mathlib.Tactic.Ring

/-! The Ward side of longitudinal-zero/proof.md (8), lines 124–140.
The ratio in each companion reading is constant during rotation of the spin.
The differentiation takes place on the sphere before applying the wave map. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram PolynomialField

variable {N : ℕ+} {β : ℝ} {x y : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)}

theorem HasWave.moment_ward (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 3 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y) (c d γ : ℝ)
    (hγ : companionMap ν W (degree_observedAxis x y c d).isPolynomial.continuous
      (degree_otherAxis x y c d).isPolynomial.continuous =
        γ • signalMap W (observedAxis x y c d)) (k : Fin 4) :
    let U := observedAxis x y c d
    let V := otherAxis x y c d
    (-axisMean ν (U ^ (k.val + 1))) + (k.val : ℝ) * axisMean ν (V^2 * U ^ (k.val - 1)) +
        readingRatio ν V (U ^ k.val) * axisMean ν U =
      γ * ((k.val : ℝ) * axisMean ν (V * U ^ (k.val - 1))) := by
  let U := observedAxis x y c d
  let V := otherAxis x y c d
  let l := readingRatio ν V (U ^ k.val)
  have hs : W (Sparse.weightedProduct (U ^ k.val) V l) = γ • W (U ^ k.val) := by
    have he := DFunLike.congr_fun hγ (Pi.single k 1)
    rw [companionMap_apply, cubicReading_single, LinearMap.smul_apply, signalMap_single] at he
    exact he
  have hU : RotationDerivative (axisGenerator x y) U V := axisDerivative_observed_xy hxy c d
  have hV : RotationDerivative (axisGenerator x y) V (-U) := axisDerivative_other_xy hxy c d
  have hpow : RotationDerivative (axisGenerator x y) (U ^ k.val)
      ((k.val : ℝ) • (V * U ^ (k.val - 1))) := by
    refine (hU.pow k.val).congr_deriv fun s => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.pow_apply]
    ring
  have hcomp : RotationDerivative (axisGenerator x y) (Sparse.weightedProduct (U ^ k.val) V l)
      ((k.val : ℝ) • (V^2 * U ^ (k.val - 1)) - U ^ (k.val + 1) + l • U) := by
    refine (hV.mul (hpow.sub (RotationDerivative.const _ l))).congr_deriv fun s => ?_
    simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.mul_apply, Pi.pow_apply, pow_succ]
    ring
  have hp : DegreeLE 3 (U ^ k.val) :=
    ((degree_observedAxis x y c d).pow k.val).mono (by omega)
  have hdeg : DegreeLE 4 (Sparse.weightedProduct (U ^ k.val) V l) :=
    (degree_otherAxis x y c d).mul (hp.sub (DegreeLE.const l))
  have he := ergodic_of_pure hν.stationary (hν.pure hN hβ)
  have hd := hw.derivative_eq_smul he hβ hdeg (hp.mono (by decide)) hxy hcomp hpow hs
  have hm := (((hV.continuous.pow 2).mul (hU.continuous.pow (k.val - 1))).const_smul
    (k.val : ℝ))
  have hn := hU.continuous.pow (k.val + 1)
  rw [axisMean_add ν (hm.sub hn) (hU.continuous.const_smul l), axisMean_sub ν hm hn,
    axisMean_smul, axisMean_smul, axisMean_smul, sub_eq_neg_add] at hd
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
