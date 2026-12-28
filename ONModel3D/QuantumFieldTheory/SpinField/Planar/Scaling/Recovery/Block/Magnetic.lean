module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Magnetic

/-! # Coding the compactly supported readings on a region

Every available bit is measurable in the region. The reverse comparison
is made modulo null sets, separately for each window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Magnetic

open Critical Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Magnetic (info info_le record evaluate Window)
open scoped Topology

variable {D : Set (Point 2)} {μ : FieldLaw 2} {b : ℕ → Cut}

theorem measurable_bits (hb : Generates D μ b) : Measurable[info D] (bits b) := by
  refine @Measurable.of_eval (Field 2) ℕ (fun _ => Bool) (info D) _ (bits b) fun i => ?_
  have hm := evaluate (hb.1 i).1.1 (hb.1 i).1.2
  have he : (fun ω => bits b ω i) = fun ω : Field 2 =>
      if ω (b i).test < (b i).level then true else false := by
    funext ω
    by_cases h : ω (b i).test < (b i).level <;> simp [bits,h]
  rw [he]
  exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const

theorem bits_le (hb : Generates D μ b) : MeasurableSpace.comap (bits b) inferInstance ≤ info D :=
  (measurable_bits hb).comap_le

theorem info_le_bits (hb : Generates D μ b) :
    info D ≤ eventuallyMeasurableSpace (MeasurableSpace.comap (bits b) inferInstance)
      (ae μ.toMeasure) := by
  have hm : Measurable[eventuallyMeasurableSpace (MeasurableSpace.comap (bits b) inferInstance)
      (ae μ.toMeasure)] (record D) := by
    refine @Measurable.of_eval (Field 2) (Window D) (fun _ => ℝ)
      (eventuallyMeasurableSpace (MeasurableSpace.comap (bits b) inferInstance)
        (ae μ.toMeasure)) _ (record D) fun f => ?_
    obtain ⟨g,hg,he⟩ := hb.2 f.val f.property
    refine (hg.comp (comap_measurable (bits b))).eventuallyMeasurable_of_eventuallyEq ?_
    filter_upwards [he] with ω hω using hω.symm
  exact hm.comap_le

theorem conditional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Y : Field 2 → E} (hb : Generates D μ b) (hY : Integrable Y μ.toMeasure) :
    μ.toMeasure[Y | info D] =ᵐ[μ.toMeasure]
      μ.toMeasure[Y | MeasurableSpace.comap (bits b) inferInstance] := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (info_le D) hY
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    (stronglyMeasurable_condExp.mono (bits_le hb)).aestronglyMeasurable
  intro s hs _
  obtain ⟨t,ht,he⟩ := info_le_bits hb _ hs
  rw [setIntegral_congr_set he,setIntegral_congr_set (f := Y) he]
  exact setIntegral_condExp ((bits_le hb).trans (info_le D)) hY ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Magnetic
end
