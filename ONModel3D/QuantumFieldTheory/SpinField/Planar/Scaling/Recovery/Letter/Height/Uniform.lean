module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Minimum.Cube
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert.Rows
import Mathlib.Topology.Order.ProjIcc

/-! Transport the independent height tables of the near blocks to
one real cube. The transported integrand vanishes off the cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Height.Minimum
open Letter.Window (Near)
open scoped ENNReal

variable {I : Type} [Fintype I]

theorem uniform {f : (Near → I → unitInterval) → ℝ≥0∞} (hf : Measurable f) :
    ∃ g : (Near × I → ℝ) → ℝ≥0∞, Measurable g ∧
      (∀ a, a ∉ cube (Near × I) → g a = 0) ∧
      (∀ a (ha : a ∈ cube (Near × I)), g a =
        f (fun x i => ⟨a (x,i),mem_cube.mp ha (x,i)⟩)) ∧
      (∫⁻ a in cube (Near × I), g a) =
        ∫⁻ e, f e ∂Measure.pi (fun _ : Near => (volume : Measure (I → unitInterval))) := by
  let project (a : Near × I → ℝ) (x : Near) (i : I) : unitInterval :=
    Set.projIcc 0 1 zero_le_one (a (x,i))
  have hm : Measurable project :=
    Measurable.of_eval fun x => Measurable.of_eval fun i =>
      continuous_projIcc.measurable.comp (measurable_pi_apply (x,i))
  let g := (cube (Near × I)).indicator (f ∘ project)
  have hg : Measurable g := (hf.comp hm).indicator (measurable_cube _)
  have hi (a) (ha : a ∈ cube (Near × I)) :
      g a = f (fun x i => ⟨a (x,i),mem_cube.mp ha (x,i)⟩) := by
    rw [show g a = f (project a) from Set.indicator_of_mem ha _]
    exact congrArg f (funext fun x => funext fun i =>
      Set.projIcc_of_mem zero_le_one (mem_cube.mp ha (x,i)))
  refine ⟨g,hg,fun _ ha => Set.indicator_of_notMem ha _,hi,?_⟩
  have hp : MeasurePreserving (MeasurableEquiv.curry Near I unitInterval) volume
      (Measure.pi (fun _ : Near => (volume : Measure (I → unitInterval)))) := by
    rw [volume_pi,volume_pi]
    exact FixedCenter.Four.Convert.curry_preserving Near I (volume : Measure unitInterval)
  rw [← (preserving_cube (Near × I)).lintegral_comp hg, ← hp.lintegral_comp hf]
  exact lintegral_congr fun e => hi _ (mem_cube.mpr fun i => (e i).property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height
