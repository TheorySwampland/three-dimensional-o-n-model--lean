module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Palm
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Frame

/-! # Adjoining an independent mark to a Palm sample

Counting the labels first and then moving a fresh independent mark
by a transformation that depends on the counted configuration preserves
the product structure of the recorded law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory

variable {Ω I Ξ Y Z : Type*}
  [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace Ξ]
  [MeasurableSpace Y] [MeasurableSpace Z]

theorem counted_product [Countable I] [MeasurableSingletonClass I]
    {S : Ω → Finset I} (hs : MeasurableSet (hits S))
    (μ : Measure Ω) [SFinite μ] (ν : ProbabilityMeasure Y) :
    MeasurePreserving (fun p : (Ω × Y) × I => ((p.1.1,p.2),p.1.2))
      (counted (μ.prod ν.toMeasure) (fun p => S p.1)) ((counted μ S).prod ν.toMeasure) := by
  have h : MeasurePreserving (fun p : (Ω × Y) × I => ((p.1.1,p.2),p.1.2))
      ((μ.prod ν.toMeasure).prod Measure.count) ((μ.prod Measure.count).prod ν.toMeasure) :=
    ((measurePreserving_prodAssoc μ Measure.count ν.toMeasure).symm _).comp
      (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc μ ν.toMeasure Measure.count))
  have he : hits (fun p : Ω × Y => S p.1) =
      (fun p : (Ω × Y) × I => ((p.1.1,p.2),p.1.2)) ⁻¹' (hits S ×ˢ (Set.univ : Set Y)) := by
    ext p
    simp [hits]
  unfold counted
  rw [Measure.restrict_prod_eq_prod_univ, he]
  exact h.restrict_preimage (hs.prod MeasurableSet.univ)

variable [Countable I] [MeasurableSingletonClass I] {μ : Measure Ω} [SFinite μ]
  {S : Ω → Finset I} {ρ : ℝ} {π : ProbabilityMeasure Ξ} {record : Ω × I → Ξ}

theorem Palm.skew (h : Palm μ S ρ π record)
    (ν : ProbabilityMeasure Y) (η : ProbabilityMeasure Z) (f : Ω × I → Y → Z)
    (hm : Measurable (Function.uncurry f))
    (hp : ∀ p, MeasurePreserving (f p) ν.toMeasure η.toMeasure) :
    Palm (μ.prod ν.toMeasure) (fun p => S p.1) ρ (π.prod η)
      (fun p => (record (p.1.1,p.2), f (p.1.1,p.2) p.1.2)) := by
  have hs : MeasurableSet (hits (fun p : Ω × Y => S p.1)) :=
    (measurable_fst.fst.prodMk measurable_snd) h.measurable
  refine ⟨hs,h.positive,?_⟩
  have : SFinite (counted μ S) := by unfold counted; infer_instance
  have he := h.law.skew_product hm
    (Filter.Eventually.of_forall (fun p => (hp p).map_eq))
  rw [Measure.prod_smul_left] at he
  exact he.comp (counted_product h.measurable μ ν)

theorem Palm.product (h : Palm μ S ρ π record) (ν : ProbabilityMeasure Y) :
    Palm (μ.prod ν.toMeasure) (fun p => S p.1) ρ (π.prod ν)
      (fun p => (record (p.1.1,p.2), p.1.2)) :=
  h.skew ν ν (fun _ => id) measurable_snd (fun _ => MeasurePreserving.id _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height

open MeasureTheory QFTInfra.Foundation
open Root (Frame offsetLaw)

theorem origin_law {L : Frame} (h : L.Wide) (k : ℕ) (D : ℝ) :
    Root.Palm (offsetLaw.toMeasure.prod law.toMeasure) (fun p => L.cellLabels p.1 0)
      L.intensity (offsetLaw.prod law)
      (fun p => (L.position p.1.1 p.2, shift k D p.2 p.1.2)) := by
  refine h.originLaw.skew law law (fun p => shift k D p.2) ?_
    (fun p => preserving_shift k D p.2)
  exact (measurable_shift k D).comp (measurable_fst.snd.prodMk measurable_snd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height
end
