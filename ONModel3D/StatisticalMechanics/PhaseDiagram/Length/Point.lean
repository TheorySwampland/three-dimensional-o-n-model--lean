module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Family

/-! The topology of single-site marginals for the constrained optimization
in continuity/sphere.md, lines 17–96. The objective and the constraint
depend only on the spin at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory
open scoped Topology

variable {N : ℕ+} {β : ℝ}

def pointLaw (ν : Family N β) : ProbabilityMeasure (Spin N) :=
  ν.val.map (fun σ => σ 0)

theorem integral_pointLaw (ν : Family N β) (F : Spin N → ℝ) (hF : Continuous F) :
    (∫ s, F s ∂(pointLaw ν).toMeasure) = ∫ σ, F (σ 0) ∂ν.val.toMeasure := by
  rw [pointLaw, ProbabilityMeasure.toMeasure_map]
  exact integral_map (measurable_pi_apply 0).aemeasurable hF.aestronglyMeasurable

@[instance_reducible] def pointTopology (N : ℕ+) (β : ℝ) : TopologicalSpace (Family N β) :=
  TopologicalSpace.induced pointLaw inferInstance

theorem compact_pointTopology (h : IsCompact (Set.range (pointLaw (N := N) (β := β)))) :
    @CompactSpace (Family N β) (pointTopology N β) := by
  let : TopologicalSpace (Family N β) := pointTopology N β
  have hi : Topology.IsInducing (pointLaw (N := N) (β := β)) := ⟨rfl⟩
  exact ⟨hi.isCompact_iff.mpr (by rw [Set.image_univ]; exact h)⟩

theorem continuous_pointReading (F : Spin N → ℝ) (hF : Continuous F) :
    Continuous[pointTopology N β, inferInstance]
      (fun ν : Family N β => ∫ σ, F (σ 0) ∂ν.val.toMeasure) := by
  let : TopologicalSpace (Family N β) := pointTopology N β
  have hp : Continuous (pointLaw (N := N) (β := β)) := continuous_induced_dom
  simp_rw [← integral_pointLaw _ F hF]
  exact (ProbabilityMeasure.continuous_integral_continuousMap (⟨F,hF⟩ : C(Spin N,ℝ))).comp hp

theorem continuous_pointCoord (i : Fin N) :
    Continuous[pointTopology N β, inferInstance] (coord (β := β) i) := by
  rw [coord_eq_moment]
  exact continuous_pointReading (fun s : Spin N => s.val i)
    ((EuclideanSpace.proj i).continuous.comp continuous_subtypeVal)

theorem continuous_pointPolynomial (j : Fin N) (F : Polynomial ℝ) :
    Continuous[pointTopology N β, inferInstance] (reading (β := β) j F) :=
  continuous_pointReading (fun s : Spin N => F.eval (s.val j))
    (F.continuous.comp ((EuclideanSpace.proj j).continuous.comp continuous_subtypeVal))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
