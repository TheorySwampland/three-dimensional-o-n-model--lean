module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Projection

/-! Linear isometries of the transverse coordinates preserve the uniform law
on the closed unit ball, used for the remaining block in
non-gaussianity/reconnect/product.md, section on finite graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {i j : Fin N}

/-- A linear isometry of the transverse space on its closed unit ball. -/
def move (e : Transverse i j ≃ₗᵢ[ℝ] Transverse i j) (u : Disc i j) : Disc i j :=
  ⟨e u.val,by
    rw [Metric.mem_closedBall,dist_zero_right,e.norm_map]
    exact disc_norm_le u⟩

theorem continuous_move (e : Transverse i j ≃ₗᵢ[ℝ] Transverse i j) : Continuous (move e) :=
  (e.continuous.comp continuous_subtypeVal).subtype_mk _

theorem move_preserving (e : Transverse i j ≃ₗᵢ[ℝ] Transverse i j) :
    MeasurePreserving (move e) (discLaw i j) (discLaw i j) := by
  have hm : Measurable e := e.continuous.measurable
  have hb : e ⁻¹' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
    ext x
    simp [Metric.mem_closedBall]
  have hd : (discLaw i j).map Subtype.val =
      (volume (Metric.closedBall (0 : Transverse i j) 1))⁻¹ •
        volume.restrict (Metric.closedBall (0 : Transverse i j) 1) := by
    rw [discLaw,discVolume,Measure.map_smul _ measurable_subtypeVal.aemeasurable,
      map_comap_subtypeVal measurableSet_closedBall]
  refine ⟨(continuous_move e).measurable,?_⟩
  apply (MeasurableEmbedding.subtypeVal measurableSet_closedBall).map_injective
  rw [Measure.map_map measurable_subtypeVal (continuous_move e).measurable]
  change (discLaw i j).map (e ∘ Subtype.val) = _
  rw [← Measure.map_map hm measurable_subtypeVal,hd,Measure.map_smul _ hm.aemeasurable]
  congr 1
  conv_lhs => rw [← hb]
  rw [← Measure.restrict_map hm measurableSet_closedBall,e.measurePreserving.map_eq]

theorem joint_preserving {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {α : Measure A}
    {μ : Measure B} [IsProbabilityMeasure α] [SFinite μ] {g : A → B → B}
    (hg : Measurable (Function.uncurry g)) (hp : ∀ a, MeasurePreserving (g a) μ μ) :
    MeasurePreserving (fun q : A × B => g q.1 q.2) (α.prod μ) μ :=
  measurePreserving_snd.comp ((MeasurePreserving.id α).skew_product hg
    (.of_forall fun a => (hp a).map_eq))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square
end
