module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery.Equal

/-! Restoring two transverse signs from the common joint law in
continuity/resample.md, lines 94–96. As in Critical.Replacement.Two,
restoring the first sign commutes with folding the second. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open Filter MeasureTheory
open scoped InnerProductSpace
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
  (positive continuous_positive limitLaw measurable_reading limit_other_positive)

variable {N : ℕ+} {β : ℝ} {e i j : Fin N} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {u v : Spin N}

theorem Dominated.folded (hν : Dominated β e ν) (hb : 0 ≤ β) (hu : u.val e = 0)
    (huv : ⟪u.val,v.val⟫_ℝ = 0) {F : SpinConfiguration N → ℝ} (hf : Continuous F) :
    (∫ τ, F τ ∂(ν.map (positive v)).toMeasure) =
      ∫ σ, ∫ τ, F τ ∂(limitLaw u β σ).toMeasure ∂(ν.map (positive u ∘ positive v)).toMeasure := by
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [integral_map (continuous_positive v).aemeasurable hf.aestronglyMeasurable,
    hν.integral hb u hu (F := fun τ => F (positive v τ)) (hf.comp (continuous_positive v)),
    integral_map ((continuous_positive u).comp (continuous_positive v)).aemeasurable
      (measurable_reading u hb hf).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall (limit_other_positive huv hb hf))

theorem equal_of_two (hb : 0 < β) (hμ : Dominated β e μ) (hν : Dominated β e ν)
    (hu : u.val e = 0) (hv : v.val e = 0) (huv : ⟪u.val,v.val⟫_ℝ = 0)
    (he : μ.map (positive u ∘ positive v) = ν.map (positive u ∘ positive v)) :
    μ = ν := by
  apply equal_of_positive hb v hv hμ hν
  apply ext_of_observe
  intro S F
  rw [hμ.folded hb.le hu huv (observe F).continuous,
    hν.folded hb.le hu huv (observe F).continuous,he]

theorem equal_of_joint (hij : i ≠ j) (hb : 0 < β) (hei : e ≠ i) (hej : e ≠ j)
    (hμ : Dominated β e μ) (hν : Dominated β e ν)
    (he : μ.toMeasure.map (Recovery.joint i j) = ν.toMeasure.map (Recovery.joint i j)) :
    μ = ν := by
  refine equal_of_two hb hμ hν ?_ ?_ (axis_orthogonal hij) (Recovery.folded_eq hij he)
  · rw [← height_axis]
    exact axis_orthogonal hei
  · rw [← height_axis]
    exact axis_orthogonal hej

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
end
