module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Polar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Real
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianTensor

/-! Decompose each vector reading into real coordinates before
comparing moments on compactly supported tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify

open Critical QFTInfra.Foundation MeasureTheory
open OrderedPhase.Flat (mixedMoment_component)

variable {μ η : FieldLaw 2}

theorem Agrees.words {D : Set (Point 2)} (he : Agrees μ η D)
    (hm : RegularLaw μ) (hn : RegularLaw η) : Words μ η D LinearMap.id :=
  Diagonal.words (show Diagonal μ η D LinearMap.id from he) hm hn (fun hf => hf.1)

theorem Agrees.power (he : Agrees μ η Set.univ) (hm : RegularLaw μ) (hn : RegularLaw η)
    (f : SpinTest 2) (hf : HasCompactSupport ⇑f) (n : ℕ) :
    (∫ ω, (ω f)^n ∂μ.toMeasure) = ∫ ω, (ω f)^n ∂η.toMeasure := by
  suffices mixedMoment μ (fun _ : Fin n => f) = mixedMoment η (fun _ : Fin n => f) by
    simpa only [mixedMoment, Fin.prod_const] using this
  rw [mixedMoment_component (fun l g => hm.products n (fun i => componentTest (l i) (g i))),
    mixedMoment_component (fun l g => hn.products n (fun i => componentTest (l i) (g i)))]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact (he.words hm hn).real hm hn isOpen_univ l (fun i => projectTest (l i) f)
    (fun i => ⟨project_compact hf (l i), Set.subset_univ _⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify
