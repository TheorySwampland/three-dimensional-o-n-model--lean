module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Definition

/-! A single free sample on a finite set has exactly the angular
density of its graph of internal bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable (Λ : Finset Site)

def localAngles (σ : SpinConfiguration 2) (i : ↥Λ) : Circle := XY.point (σ i.val)

theorem continuous_localAngles : Continuous (localAngles Λ) :=
  continuous_pi fun i => XY.point.continuous.comp (continuous_apply i.val)

theorem continuous_restrict : Continuous (restrict Λ) :=
  (continuous_pi fun i : ↥Λ => (continuous_apply i.val).comp continuous_fst).prodMk
    (continuous_pi fun i : ↥Λ => (continuous_apply i.val).comp continuous_snd)

private theorem local_fill (η : Pattern 2 Λ) :
    localAngles Λ (fillRegion Λ XY.aligned η) = XY.points ↥Λ η := by
  funext i
  rw [localAngles,fillRegion,dite_eq_left i.property]
  rfl

private theorem graph_weight (η : Pattern 2 Λ) :
    QFTModel.ONModel3D.weight betaChi Λ 0 η =
      XY.angleWeight (graph Λ).charge (graph Λ).coupling 1 (XY.points ↥Λ η) := by
  have he := XY.Current.angleWeight_internal .blue betaChi (Finset.Subset.refl Λ)
    (XY.points ↥Λ η)
  rw [XY.Current.interaction_internal] at he
  rw [graph,Bridge.freeGraph_charge]
  exact (XY.free_weight betaChi (Finset.Subset.refl Λ) η).trans he.symm

theorem finite_single {F : (↥Λ → Circle) → ℝ} (hF : Continuous F) :
    (∫ σ, F (localAngles Λ σ) ∂(XY.freeLaw betaChi Λ).toMeasure) =
      (∫ z, F z * XY.angleWeight (graph Λ).charge (graph Λ).coupling 1 z ∂XY.product ↥Λ) /
        Bridge.vacuum (graph Λ) 1 := by
  let G : C(SpinConfiguration 2,ℝ) := ⟨_,hF.comp (continuous_localAngles Λ)⟩
  change (∫ σ, G σ ∂(volumeLaw betaChi Λ 0 XY.aligned).toMeasure) = _
  rw [integral_volumeLaw,finiteExpectation,← (XY.points_preserving ↥Λ).integral_comp
    (XY.points ↥Λ).measurableEmbedding]
  have hz : Bridge.vacuum (graph Λ) 1 =
      ∫ η, QFTModel.ONModel3D.weight betaChi Λ 0 η ∂reference 2 Λ := by
    rw [graph,Bridge.freeGraph_vacuum,XY.Current.freePartition_eq_integral]
  rw [hz]
  refine congrArg (· / _) (integral_congr_ae (.of_forall fun η => ?_))
  simp only [G,ContinuousMap.coe_mk,Function.comp_apply,local_fill,graph_weight]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
end
