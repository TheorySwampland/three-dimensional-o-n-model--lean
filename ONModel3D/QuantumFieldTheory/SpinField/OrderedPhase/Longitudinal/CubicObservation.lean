module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RatioWard
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.OddReading
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CubicReading
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.InclinedRecord

/-! An observation of the inclined coordinate. Given the transverse span
for Z times this cubic, the rotation derivative fixes the centering ratio
and the signed comparison gives the other span, including zero signals.
See longitudinal-zero/short.md, lines 30–48. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Longitudinal

open PolynomialField
open Sparse (weightedProduct)

variable {N : ℕ+} {β c d : ℝ} {x y z : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)} {a : Fin 4 → ℝ}

theorem continuous_cubicDeriv (a : Fin 4 → ℝ) : Continuous (cubicDeriv a) :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_cubicDeriv a u).continuousAt

theorem RotationDerivative.cubic_comp {B : Infrared.Generator N} {F G : Spin N → ℝ}
    (h : RotationDerivative B F G) (a : Fin 4 → ℝ) :
    RotationDerivative B (cubic a ∘ F) (fun s => G s * cubicDeriv a (F s)) := by
  have hc : Continuous (cubic a) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_cubic a u).continuousAt
  refine ⟨hc.comp h.continuous,h.continuous_deriv.mul
    ((continuous_cubicDeriv a).comp h.continuous),fun s t => ?_⟩
  exact ((hasDerivAt_cubic a _).comp t (h.deriv s t)).congr_deriv (mul_comm _ _)

theorem weighted_axis_mean_zero (hν : Face.IsMaximal β x ν) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (hxz : x ≠ z) (hyz : y ≠ z) (F : ℝ → ℝ) (c d l : ℝ) :
    axisMean ν (weightedProduct (F ∘ observedAxis x y c d) (axisValue z) l) = 0 := by
  apply axisMean_zero_of_odd hν hN hβ hxz
  intro s
  have he : observedAxis x y c d (rotateSpin (axisFlip z) s) = observedAxis x y c d s := by
    change c * axisFlip z s.val x + d * axisFlip z s.val y = _
    rw [axisFlip_other hxz,axisFlip_other hyz]
    rfl
  simp only [weightedProduct,Function.comp_apply,axisValue_flip_self,he,neg_mul]

theorem HasWave.cubic_observation (hw : HasWave (encode N) ν W)
    (hν : Face.IsMaximal β x ν) (hN : 5 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcd : c^2 + d^2 = 1) (hd : 0 < d) (hF : IsRecordResponse (cubic a))
    (hs : W (axisValue z * cubicReading (observedAxis x y c d) a) ∈
      Submodule.span ℝ {W (axisValue z)}) :
    let U := observedAxis x y c d
    let V := otherAxis x y c d
    let P := cubicReading U a
    W (weightedProduct P V (readingRatio ν V P)) ∈ Submodule.span ℝ {W P} := by
  intro U V P
  have hU := degree_observedAxis x y c d
  have hV := degree_otherAxis x y c d
  have hP : DegreeLE 3 (cubic a ∘ U) := by
    rw [← cubicReading_apply]
    exact degree_cubicReading hU a
  have hmv : axisMean ν V ≠ 0 := (axisMean_companion hν hxy c d).trans_ne (mul_pos hd hm).ne'
  have hs' : W (axisValue z * (cubic a ∘ U)) ∈ Submodule.span ℝ {W (axisValue z)} := by
    rw [← cubicReading_apply]
    exact hs
  have hz := hw.zero_weighted_of_span (c := c) (R := cubicDeriv a ∘ U) (P := cubic a ∘ U)
    hν (by omega) hβ hm hxy hxz hyz hd hP
    ((axisDerivative_observed_xz hxy hxz hyz c d).cubic_comp a)
    ((axisDerivative_observed_yz hxy hxz hyz c d).cubic_comp a)
    ((continuous_cubicDeriv a).comp hU.isPolynomial.continuous) hs'
  change W (weightedProduct (cubicReading U a) V (readingRatio ν V (cubicReading U a))) ∈
    Submodule.span ℝ {W (cubicReading U a)}
  rw [cubicReading_apply]
  exact inclined_wave_mem (l := readingRatio ν V (cubic a ∘ U)) hN hβ hν hw hxy hxz hyz hcd hd.le hF hP
    (axisMean_weightedProduct ν (V := V) (P := cubic a ∘ U)
      hV.isPolynomial.continuous hP.isPolynomial.continuous hmv)
    (weighted_axis_mean_zero hν (by omega) hβ hxz hyz (cubic a) c d _) hz

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
