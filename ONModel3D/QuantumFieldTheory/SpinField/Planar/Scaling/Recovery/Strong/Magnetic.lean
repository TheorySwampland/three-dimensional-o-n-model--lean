module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Magnetic.Definition
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable

/-! # The magnetic sigma algebra of the reference cube

Each threshold is a measurable function of the local magnetic record.
In the reverse direction, each supported real reading has a version
on the bit stream. The sigma algebra modulo null sets lets us use these
versions one at a time even for an uncountable family of tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Magnetic

open Critical Scaling MeasureTheory Filter QFTInfra.Foundation

variable {μ : FieldLaw 2} {b : ℕ → Cut}

theorem measurable_bits (hb : Generates μ b) : Measurable[info cube] (bits b) := by
  refine @Measurable.of_eval (Field 2) ℕ (fun _ => Bool) (info cube) _ (bits b) fun i => ?_
  have hm := evaluate (hb.1 i).1.1 (hb.1 i).1.2
  have he : (fun ω => bits b ω i) = fun ω : Field 2 =>
      if ω (b i).test < (b i).level then true else false := by
    funext ω
    by_cases h : ω (b i).test < (b i).level <;> simp [bits,h]
  rw [he]
  exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const

theorem bits_le (hb : Generates μ b) : MeasurableSpace.comap (bits b) inferInstance ≤ info cube :=
  (measurable_bits hb).comap_le

theorem info_le_bits (hb : Generates μ b) :
    info cube ≤ eventuallyMeasurableSpace (MeasurableSpace.comap (bits b) inferInstance)
      (ae μ.toMeasure) := by
  have hm : Measurable[eventuallyMeasurableSpace (MeasurableSpace.comap (bits b) inferInstance)
      (ae μ.toMeasure)] (record cube) := by
    refine @Measurable.of_eval (Field 2) (Window cube) (fun _ => ℝ)
      (eventuallyMeasurableSpace (MeasurableSpace.comap (bits b) inferInstance)
        (ae μ.toMeasure)) _ (record cube) fun f => ?_
    obtain ⟨g,hg,he⟩ := hb.2 f.val f.property
    refine (hg.comp (comap_measurable (bits b))).eventuallyMeasurable_of_eventuallyEq ?_
    filter_upwards [he] with ω hω using hω.symm
  exact hm.comap_le

theorem conditional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Y : Field 2 → E} (hb : Generates μ b) (hY : Integrable Y μ.toMeasure) :
    μ.toMeasure[Y | info cube] =ᵐ[μ.toMeasure]
      μ.toMeasure[Y | MeasurableSpace.comap (bits b) inferInstance] := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (info_le cube) hY
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    (stronglyMeasurable_condExp.mono (bits_le hb)).aestronglyMeasurable
  intro s hs _
  obtain ⟨t,ht,he⟩ := info_le_bits hb _ hs
  rw [setIntegral_congr_set he,setIntegral_congr_set (f := Y) he]
  exact setIntegral_condExp ((bits_le hb).trans (info_le cube)) hY ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Magnetic
end
