module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianTensor

/-! A joint vector moment is the sum over assignments of one real
component to each slot. The two lists of vector tests can differ. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector

open Critical FirstZero MeasureTheory
open OrderedPhase.Flat (mixedMoment_component)

variable {μ : FieldLaw 2}

theorem mixedMoment_eq (hm : RegularLaw μ) {k : ℕ} (f g : Fin k → SpinTest 2)
    (he : ∀ l : Fin k → Fin 2,
      Ball.RealWord μ l (fun i => projectTest (N := 2) (l i) (f i)) =
        Ball.RealWord μ l (fun i => projectTest (N := 2) (l i) (g i))) :
    mixedMoment μ f = mixedMoment μ g := by
  have expand := mixedMoment_component (μ := μ) (n := k)
    (fun l u => hm.products k (fun i => componentTest (l i) (u i)))
  rw [expand f, expand g]
  exact Finset.sum_congr rfl fun l _ => he l

theorem power_eq (hm : RegularLaw μ) (f g : SpinTest 2) (k : ℕ)
    (he : ∀ l : Fin k → Fin 2,
      Ball.RealWord μ l (fun i => projectTest (N := 2) (l i) f) =
        Ball.RealWord μ l (fun i => projectTest (N := 2) (l i) g)) :
    (∫ ω, (ω f) ^ k ∂μ.toMeasure) = ∫ ω, (ω g) ^ k ∂μ.toMeasure := by
  simpa only [mixedMoment, Fin.prod_const] using
    mixedMoment_eq hm (fun _ : Fin k => f) (fun _ => g) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector
