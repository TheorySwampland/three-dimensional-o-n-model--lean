module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Support.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Support.General

/-! Scaling all the evaluation coordinates by one and the same number
does not move the localization region. In particular the transport of
a product uses the joint field law, including for exterior readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial


open Uniqueness.Rank.Radial.Wall.Read (gain)
open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation Stress
open Equator.Rigid (normalizedLaw)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open scoped Topology

variable {Q : FieldLaw 2} {U : Set (Point 2)} {f g : Field 2 → ℝ}

def normed (Q : FieldLaw 2) (c : Spacing) (f : Field 2 → ℝ) (ω : Field 2) :=
  f ((c.val / gain Q) • ω)

theorem normed_measurable (Q : FieldLaw 2) (c : Spacing) (hf : Measurable[info U] f) :
    Measurable[info U] (normed Q c f) := by
  suffices ht : @Measurable (Field 2) (Field 2) (info U) (info U)
      (fun ω => (c.val / gain Q) • ω) from hf.comp ht
  unfold info
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info U
  exact Measurable.of_eval fun k => measurable_const.mul (evaluate k.property.1 k.property.2)

theorem normed_preserves (c : Spacing) (hg : 0 < gain Q) :
    MeasurePreserving (fun ω : Field 2 => (c.val / gain Q) • ω)
      (normalizedLaw Q).toMeasure (Q.map fun ω => c.val • ω).toMeasure := by
  refine ⟨(continuous_const_smul _).measurable,?_⟩
  rw [← (Uniqueness.Rank.Radial.Wall.Read.preserves Q).map_eq,
    Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable,
    ProbabilityMeasure.toMeasure_map]
  simp only [Function.comp_def,smul_smul,div_mul_cancel₀ _ hg.ne']

theorem normed_integral (c : Spacing) (hg : 0 < gain Q) (hf : Measurable f) :
    (∫ ω, normed Q c f ω ∂(normalizedLaw Q).toMeasure) =
      ∫ ω, f ω ∂(Q.map fun ω => c.val • ω).toMeasure := by
  have hp := normed_preserves c hg
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

theorem normed_abs (c : Spacing) (hg : 0 < gain Q) (hf : Measurable f) :
    (∫ ω, |normed Q c f ω| ∂(normalizedLaw Q).toMeasure) =
      ∫ ω, |f ω| ∂(Q.map fun ω => c.val • ω).toMeasure :=
  normed_integral c hg hf.abs

theorem normed_sq (c : Spacing) (hg : 0 < gain Q) (hf : Measurable f) :
    (∫ ω, normed Q c f ω ^ 2 ∂(normalizedLaw Q).toMeasure) =
      ∫ ω, f ω ^ 2 ∂(Q.map fun ω => c.val • ω).toMeasure :=
  normed_integral c hg (hf.pow_const 2)

theorem normed_mul (c : Spacing) (hg : 0 < gain Q) (hf : Measurable f) (hg' : Measurable g) :
    (∫ ω, normed Q c f ω * normed Q c g ω ∂(normalizedLaw Q).toMeasure) =
      ∫ ω, f ω * g ω ∂(Q.map fun ω => c.val • ω).toMeasure :=
  normed_integral c hg (hf.mul hg')

theorem normed_memLp (c : Spacing) (hg : 0 < gain Q)
    (h : MemLp f 2 (Q.map fun ω => c.val • ω).toMeasure) :
    MemLp (normed Q c f) 2 (normalizedLaw Q).toMeasure :=
  h.comp_measurePreserving (normed_preserves c hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial
end
