module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Magnetization
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Stationary

/-! A sign replacement along a transverse axis preserves the component
of the magnetization normal to the supporting face. This identity
holds for every initial spin law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
  (positive replacement integral_replacement_positive upper_val)

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem positive_coordinate (e : Fin N) (u : Spin N) (hu : u.val e = 0)
    (σ : SpinConfiguration N) (x : Site) : (positive u σ x).val e = (σ x).val e := by
  rw [positive,upper_val,Sign.foot]
  simp [hu]

theorem magnetization_replacement_eq (e : Fin N) (u : Spin N) (hu : u.val e = 0)
    (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    magnetization (replacement u hβ μ) e = magnetization μ e := by
  have hc : Continuous fun σ : SpinConfiguration N => (σ 0).val e :=
    (EuclideanSpace.proj e).continuous.comp (continuous_spin N 0)
  rw [magnetization_apply,magnetization_apply]
  simpa only [positive_coordinate e u hu] using integral_replacement_positive u hβ μ hc

theorem magnetization_replacement_maximal (e : Fin N) (u : Spin N) (hu : u.val e = 0)
    (hβ : 0 ≤ β) (hm : magnetization μ e = spontaneousMagnetization N β) :
    magnetization (replacement u hβ μ) e = spontaneousMagnetization N β :=
  (magnetization_replacement_eq e u hu hβ μ).trans hm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
end
