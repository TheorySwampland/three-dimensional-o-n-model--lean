module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Mark

/-! Link the ordered finite history to its exact marginal and the
multibox estimate. The same probability is used for all rows and all
subsets of tasks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open MeasureTheory StatisticalMechanics NonGaussian
open Frontier (Ordered Sample)
open LayerBridge.Exterior (read continuous_read)
open scoped Classical

variable {Λ : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {K : Ordered I A (Pattern 2 Λ)}

omit [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
theorem measurable_law (hk : ∀ i w, Measurable fun η => (K.kernel i η w).mass (w i)) :
    ∀ w, Measurable fun η => (K.law η).mass w := by
  intro w
  exact Finset.measurable_fun_prod _ fun i _ => hk i w

theorem sample (hν : IsFreeBoundaryState betaChi ν)
    (hk : ∀ i w, Measurable fun η => (K.kernel i η w).mass (w i)) :
    Sample ν (read Λ) K (trial ν K.law) ∧ IsProbabilityMeasure (trial ν K.law) :=
  ⟨⟨(continuous_read _).measurable,hk,fun _ hf => mean hν (measurable_law hk) hf⟩,
    probability hν (measurable_law hk)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
