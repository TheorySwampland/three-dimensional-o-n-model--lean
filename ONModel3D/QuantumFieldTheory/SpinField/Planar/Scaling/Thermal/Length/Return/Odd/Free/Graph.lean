module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Mean.Single

/-! Use the inverse temperature of the active row in the
finite graph and its angular density. Both samples use this
same graph and the same partition function. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

namespace Free
open Collision Collision.Replica Collision.Replica.Free

open MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : State}

@[expose] noncomputable def temperature (hν : Active ν) := Classical.choose hν

theorem positive (hν : Active ν) : 0 < temperature hν := (Classical.choose_spec hν).1.1

theorem state_eq (hν : Active ν) : ν = XY.freeState (temperature hν) :=
  (Classical.choose_spec hν).2

@[expose] noncomputable def graphOf (hν : Active ν) (Λ : Finset Site) :=
  Bridge.freeGraph (positive hν).le Λ

variable (hν : Active ν) (Λ : Finset Site)

private theorem local_fill (η : Pattern 2 Λ) :
    localAngles Λ (fillRegion Λ XY.aligned η) = XY.points ↥Λ η := by
  funext i
  rw [localAngles,fillRegion,dite_eq_left i.property]
  rfl

private theorem graph_weight (η : Pattern 2 Λ) :
    QFTModel.ONModel3D.weight (temperature hν) Λ 0 η =
      XY.angleWeight (graphOf hν Λ).charge (graphOf hν Λ).coupling 1 (XY.points ↥Λ η) := by
  have he := XY.Current.angleWeight_internal .blue (temperature hν) (Finset.Subset.refl Λ)
    (XY.points ↥Λ η)
  rw [XY.Current.interaction_internal] at he
  rw [graphOf,Bridge.freeGraph_charge]
  exact (XY.free_weight (temperature hν) (Finset.Subset.refl Λ) η).trans he.symm

theorem finite_single {F : (↥Λ → Circle) → ℝ} (hF : Continuous F) :
    (∫ σ, F (localAngles Λ σ) ∂(XY.freeLaw (temperature hν) Λ).toMeasure) =
      (∫ z, F z * XY.angleWeight (graphOf hν Λ).charge (graphOf hν Λ).coupling 1 z ∂XY.product ↥Λ) /
        Bridge.vacuum (graphOf hν Λ) 1 := by
  let G : C(SpinConfiguration 2,ℝ) := ⟨_,hF.comp (continuous_localAngles Λ)⟩
  change (∫ σ, G σ ∂(volumeLaw (temperature hν) Λ 0 XY.aligned).toMeasure) = _
  rw [integral_volumeLaw,finiteExpectation,← (XY.points_preserving ↥Λ).integral_comp
    (XY.points ↥Λ).measurableEmbedding]
  have hz : Bridge.vacuum (graphOf hν Λ) 1 =
      ∫ η, QFTModel.ONModel3D.weight (temperature hν) Λ 0 η ∂reference 2 Λ := by
    rw [graphOf,Bridge.freeGraph_vacuum,XY.Current.freePartition_eq_integral]
  rw [hz]
  refine congrArg (· / _) (integral_congr_ae (.of_forall fun η => ?_))
  simp only [G,ContinuousMap.coe_mk,Function.comp_apply,local_fill,graph_weight]

end Free

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
