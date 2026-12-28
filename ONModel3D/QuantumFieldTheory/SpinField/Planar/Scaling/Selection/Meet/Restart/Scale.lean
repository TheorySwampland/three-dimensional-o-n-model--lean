module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Weak

/-! A fixed change of magnetic unit can be made either before the
draw or inside the local rule. It preserves locality of the rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart

open Reference Critical MeasureTheory Recovery.Smooth.Exterior QFTInfra.Foundation

variable {A : Type} [Fintype A] {U : Reader A}

def rescale (c : Spacing) (U : Reader A) : Reader A where
  law ω := U.law (c.val • ω)
  measurable a := (U.measurable a).comp (continuous_const_smul _).measurable

theorem scaling (W : Set (Point 2)) (c : Spacing) :
    @Measurable (Field 2) (Field 2) (information W) (information W) (fun ω => c.val • ω) := by
  unfold information
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := information W
  exact Measurable.of_eval fun f => measurable_const.mul (evaluate f.property)

theorem Tight.rescale (hU : Tight U) (c : Spacing) : Tight (Restart.rescale c U) :=
  fun a => (hU a).comp (scaling _ c)

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem draw_rescale (U : Reader A) (μ : FieldLaw 2) (c : Spacing) :
    (rescale c U).sensor.draw μ = U.sensor.draw (μ.map (fun ω => c.val • ω)) := by
  apply entries_injective
  funext V v
  have hm : Measurable fun ω => ∏ i : ↥V, (U.sensor.read ω i).mass (v i) :=
    Finset.measurable_prod _ fun i _ => U.sensor.measurable _ _
  rw [Sensor.draw_entries,Sensor.draw_entries,ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_const_smul _).measurable.aemeasurable hm.aestronglyMeasurable]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart
