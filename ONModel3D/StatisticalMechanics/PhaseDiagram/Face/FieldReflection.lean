module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.SiteMirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.BondMirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.StrongMixing

/-! Reflection positivity of a common field limit, periodic.md, lines 42–56.
The dyadic tori supply cubic symmetry and both kinds of axis planes.
Each skew geometry supplies the diagonal plane for its own normal. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open Filter MeasureTheory
open scoped Topology
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.Critical
  (axis_all_offsets diagonal_all_offsets cubic_of_tendsto skewProjection)
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem reflectionPositive_of_fields (ht : IsTranslationInvariant ν)
    (hp : IsPureGibbsState β ν) (hg : IsGibbsState β ν) (hb : 0 ≤ β)
    (e : Fin N) {h : ℕ → ℝ}
    (hu : Tendsto (fun k => fieldState β (dyadicProjection k) e (h k)) atTop (𝓝 ν))
    (hd : ∀ i j : Fin 3, i ≠ j → ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
      Tendsto (fun k => fieldState β (skewProjection k i j ε) e (h k)) atTop (𝓝 ν)) :
    IsReflectionPositiveState ν.toMeasure := by
  have hc := cubic_of_tendsto hu (Eventually.of_forall fun k => cubic_fieldState β k e (h k))
  refine reflectionPositive_of_pure ht hp hg hc (fun i => ?_) (fun i j hij ε hε => ?_)
  · exact axis_all_offsets ht hc i
      (wholePlane_of_dyadic (φ := id) tendsto_id hu i)
      (bondPlane_of_dyadic hb e (φ := id) tendsto_id hu i)
  · exact diagonal_all_offsets ht hc i j hij ε hε
      (diagonal_of_skew i j ε hij hε (φ := id) tendsto_id (hd i j hij ε hε))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
