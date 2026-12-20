module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisDerivative
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WaveSymmetry
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallRotation
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation
import Mathlib.Analysis.Calculus.MeanValue

/-! The transverse rotation identity in longitudinal-zero/short.md, lines 47–48.
The field coordinate stays fixed along the entire rotation, so differentiating
the invariant one-site mean gives zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {x y z : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem axisMean_rotate (hν : Face.IsMaximal β x ν) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (hu : ∀ v, U v x = v x) (F : Spin N → ℝ) :
    axisMean ν (F ∘ rotateSpin U) = axisMean ν F := by
  have hr := rotateConfig_measurePreserving U ν
  rw [rotateLaw_eq_of_maximal hν hN hβ U hu] at hr
  exact hr.integral_comp (rotateConfig U).measurableEmbedding (fun σ => F (σ 0))

theorem axisGenerator_rotation_other (hxy : x ≠ y) (hxz : x ≠ z) (t : ℝ) (v : SpinSpace N) :
    (axisGenerator y z).rotation t v x = v x := by
  have hd (s : ℝ) : HasDerivAt (fun r => (axisGenerator y z).rotation r v x) 0 s := by
    refine ((EuclideanSpace.proj (𝕜 := ℝ) x).hasFDerivAt.comp_hasDerivAt s
      ((axisGenerator y z).hasDerivAt_rotation s v)).congr_deriv ?_
    change (axisGenerator y z).op ((axisGenerator y z).rotation s v) x = 0
    simp [axisGenerator, Infrared.planeGenerator_apply, hxy, hxz]
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [Infrared.Generator.rotation_zero_apply] using he

theorem axisMean_derivative_zero {F G : Spin N → ℝ} (hν : Face.IsMaximal β x ν)
    (hN : 3 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y) (hxz : x ≠ z)
    (h : RotationDerivative (axisGenerator y z) F G) : axisMean ν G = 0 := by
  let U := (axisGenerator y z).rotation
  let A (t : ℝ) (σ : SpinConfiguration N) := rotateSpin (U t) (σ 0)
  have hA : Continuous (Function.uncurry A) := by
    have hc : Continuous (fun p : ℝ × SpinConfiguration N => (p.1, (p.2 0).val)) :=
      continuous_fst.prodMk (continuous_subtypeVal.comp ((continuous_apply 0).comp continuous_snd))
    exact ((axisGenerator y z).continuous_rotation.comp hc).subtype_mk
      (fun p => (A p.1 p.2).property)
  have hm (t : ℝ) (P : Spin N → ℝ) : (∫ σ, P (A t σ) ∂ν.toMeasure) = axisMean ν P :=
    axisMean_rotate hν hN hβ (U t) (axisGenerator_rotation_other hxy hxz t) P
  have hd := Infrared.hasDerivAt_integral_compact (μ := ν.toMeasure)
    (fun t σ => F (A t σ)) (fun t σ => G (A t σ))
    (fun _ => (h.continuous.comp hA).comp (continuous_const.prodMk continuous_id))
    (h.continuous_deriv.comp hA) (fun t σ => h.deriv (σ 0) t) 0
  simp only [hm] at hd
  exact hd.unique (hasDerivAt_const _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
