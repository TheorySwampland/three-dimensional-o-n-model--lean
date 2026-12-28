module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Edge

/-! # Long edges from the total variation of two spin windows

All the report noise and both physical height parameters are integrated
on their original laws. The same comparison controls every assignment
of velocity labels to a tuple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open Posterior Height.Endpoint

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ)
    (ω : Sample) (k : Label) (a : Bool) (S : Finset Label)

theorem layer_tv_test (A B : Finset Site) :
    Gap.Report.Test (fun η => tv ν ((N.family W ν r ω k a S).signal
      (Height.level N.k N.D η)) A B) 2 :=
  (Height.Variation.tv_test ν (N.family W ν r ω k a S).measurable_signal A B).comp
    (show Measurable (Height.level N.k N.D) from
      Measurable.of_eval (Height.measurable_level N.k N.D))

theorem layer_distance_tv (s : ↥S) {n : ℕ} (q : Fin n → ↥S) (l : Fin n)
    {A B : Finset Site} (ha : N.footprint r ω (q l) ⊆ A)
    (hb : ∀ t, t ≠ l → N.footprint r ω (q t) ⊆ B)
    {E : ℝ} (h : (∫ η, tv ν ((N.family W ν r ω k a S).signal
      (Height.level N.k N.D η)) A B ∂Height.law.toMeasure) ≤ E)
    (b : Fin n → Axis) :
    (∫ η, Trim.distance (N.layerRow W ν r ω k a S s η) ν q b l ∂Height.law.toMeasure) ≤ E := by
  refine (integral_mono_of_nonneg (.of_forall fun _ => Trim.distance_nonneg ..)
    ((N.layer_tv_test W ν r ω k a S A B).integrable _) ?_).trans h
  refine Filter.Eventually.of_forall fun η => ?_
  let x := Height.level N.k N.D η
  exact tuple_le_tv ν ((N.family W ν r ω k a S).signal_measurable x)
    ((N.family W ν r ω k a S).velocity_measurable x) q b l
    (N.record_support W ν r ω k a S s (q l) x (b l) ha)
    (fun t ht => N.record_support W ν r ω k a S s (q t) x (b t) (hb t ht))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
