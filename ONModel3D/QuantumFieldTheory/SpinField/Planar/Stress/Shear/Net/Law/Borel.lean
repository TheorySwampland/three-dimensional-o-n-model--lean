module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Design
import SchwartzNuclear.HermiteNuclear
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Pointwise measurability of a family of Schwartz windows suffices
for joint measurability of their field evaluations. Countably many
point samples separate the windows, and the Schwartz space is Polish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open TopologicalSpace

theorem polish_realTest : PolishSpace RealTest := by
  have : (uniformity RealTest).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  have : IsCompletelyMetrizableSpace RealTest :=
    IsCompletelyMetrizableSpace.of_completeSpace_metrizable
  infer_instance

theorem measurable_component {A : Type} [MeasurableSpace A] {f : A → RealTest}
    (hf : ∀ x, Measurable fun a => f a x) (i : Fin 2) :
    Measurable fun p : A × Field 2 => p.2 (componentTest i (f p.1)) := by
  have := polish_realTest
  borelize RealTest
  let sample : RealTest → ℕ → ℝ := fun g n => g (denseSeq (Point 2) n)
  have hc : Continuous sample := continuous_pi fun n =>
    ((BoundedContinuousFunction.evalCLM ℝ (denseSeq (Point 2) n)).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℝ _ ℝ)).continuous
  have hi : Function.Injective sample := by
    intro g k h
    have he : ⇑g = ⇑k := Continuous.ext_on (denseRange_denseSeq (Point 2))
      g.continuous k.continuous (by rintro _ ⟨n,rfl⟩; exact congrFun h n)
    exact SchwartzMap.ext fun x => congrFun he x
  have hm : Measurable f := (hc.measurableEmbedding hi).measurable_comp_iff.mp
    (Measurable.of_eval fun n => hf _)
  have hv : Continuous (fun g => componentTest (N := 2) i g) :=
    (SchwartzMap.postcompCLM
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1:ℝ)))).continuous
  exact (measurable_eval hv).comp ((hm.comp measurable_fst).prodMk measurable_snd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
