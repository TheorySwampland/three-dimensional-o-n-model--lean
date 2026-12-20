module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.OneJoint
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Cluster
public import IsingI.Uniqueness

/-! The one coordinate determines the entire vector moment family.
Its rotation law is the existing Ising law of the same full distributions,
including all contacts. The general joint OS record supplies the remaining
fields on unrestricted Schwartz tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Scalar

open MeasureTheory Filter QFTInfra.Foundation
open OneComponent
open QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open QFTModel.Ising3D (TemperedField)
open QFTModel.Ising3D.QuantumFieldTheory
  (MomentDistribution RepresentsFieldMoments IsEuclideanInvariant)

variable {μ : FieldLaw 1} {M : MomentFamily 1} {T : MomentDistribution}

def stripLabels (M : MomentFamily 1) : MomentDistribution := fun n => M n (fun _ => 0)

theorem represents (hm : RepresentsMoments μ M) :
    RepresentsFieldMoments (scalarLaw μ) (stripLabels M) := by
  intro n f
  obtain ⟨hi,g,hg,he⟩ := hm n (fun _ => 0) f
  have hc : Continuous (fun ω : TemperedField => ∏ i, ω (f i)) :=
    continuous_finsetProd _ fun i _ => continuous_eval_const _
  refine ⟨?_,g,hg,?_⟩
  · rw [scalarLaw,ProbabilityMeasure.toMeasure_map,integrable_map_measure
      hc.aestronglyMeasurable (component 0).continuous.measurable.aemeasurable]
    exact hi
  · rw [Ising3D.QuantumFieldTheory.mixedMoment,scalarLaw,ProbabilityMeasure.toMeasure_map,
      integral_map (component 0).continuous.measurable.aemeasurable hc.aestronglyMeasurable]
    exact he

theorem identify (hm : RepresentsMoments μ M) (ht : RepresentsFieldMoments (scalarLaw μ) T)
    (n : ℕ) (l : Fin n → Fin (1 : ℕ+)) : M n l = T n := by
  have he : l = fun _ => 0 := funext fun i => Subsingleton.elim (α := Fin 1) (l i) _
  rw [he]
  exact congrFun (IsingI.momentDistribution_unique (represents hm) ht) n

theorem os {ν : ProbabilityMeasure (SpinConfiguration 1)} {a : ℕ → Spacing}
    (h : JointConvergence ν a M jointFilter) (hr : IsReflectionPositiveState ν.toMeasure)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν) (ha : Vanishing a)
    (hm : RepresentsMoments μ M) (ht : RepresentsFieldMoments (scalarLaw μ) T)
    (hi : IsEuclideanInvariant T) : IsOSMultiplet M := by
  apply h.os_of_rotation hr hp he ha hm
  intro n l Q hQ _ f g hfg
  rw [identify hm ht n l]
  exact hi n Q 0 hQ f g (fun x => by simpa using hfg x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Scalar
end
