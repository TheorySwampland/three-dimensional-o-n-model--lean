module

public import ONModel3D.StatisticalMechanics.FixedCenter.AxisBoundary
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Isotropic
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Stabilizer
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Changing the aligned boundary axis along the same filter as in
center-plane/twoblock.md, lines 28–36. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory PhaseDiagram
open scoped Topology InnerProductSpace

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem PhaseDiagram.IsIsotropic.translate (hi : IsIsotropic ν) (a : Site) :
    IsIsotropic (translate a ν) := by
  intro U
  refine Eq.trans (b := StatisticalMechanics.translate a (rotateLaw U ν)) ?_
    (congrArg (StatisticalMechanics.translate a) (hi U))
  apply ProbabilityMeasure.toMeasure_injective
  simp only [StatisticalMechanics.translate, rotateLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (continuous_shift a).measurable (rotateConfig U).measurable,
    Measure.map_map (rotateConfig U).measurable (continuous_shift a).measurable]
  rfl

namespace FixedCenter

variable {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site} {β : ℝ} {i : Fin N}

theorem tendsto_aligned_axis (j : Fin N) (hi : IsIsotropic ν)
    (ht : Tendsto (fun n => aligned β i (Ω n)) l (𝓝 ν)) :
    Tendsto (fun n => aligned β j (Ω n)) l (𝓝 ν) := by
  let U := (Submodule.span ℝ ({Length.pole i - Length.pole j} : Set (SpinSpace N)))ᗮ.reflection
  have hu : U (Length.pole i) = Length.pole j :=
    Submodule.reflection_sub ((Length.norm_pole i).trans (Length.norm_pole j).symm)
  have hr := ((continuous_rotateLaw U).tendsto ν).comp ht
  rw [hi U] at hr
  refine hr.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, aligned, rotate_updateLaw]
  exact congrArg (updateLaw β (Ω n)) (funext fun _ => Subtype.ext hu)

end FixedCenter
end QFTModel.ONModel3D.StatisticalMechanics
