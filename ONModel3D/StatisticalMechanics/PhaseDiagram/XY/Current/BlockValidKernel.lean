module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlockValidWeight
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyFactor

/-! Given the common exterior coordinates, the interiors have the
product of the prescribed local conditional laws. Both the atomic and
the measure identities include exterior configurations of zero mass. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

namespace Placement

open MeasureTheory ProbabilityTheory

variable {Λ U V S : Finset Site} {n : ℕ} (P : Placement Λ U V n) (hS : S ⊆ V)
    (hV : neighborhood S ⊆ V) (h : incidentBonds U ⊆ internalBonds Λ) {β : ℝ}

theorem countable_split : Countable (P.Outer hS × (Fin n → Region S S)) :=
  Countable.of_equiv (Region Λ U) (P.split hS)

theorem countable_outer : Countable (P.Outer hS) := by
  have hs : Function.Surjective (fun z : Region Λ U => (P.split hS z).1) := by
    intro u
    exact ⟨(P.split hS).symm (u,fun _ => emptyRegion S),by simp only [Equiv.apply_symm_apply]⟩
  exact hs.countable

theorem referenceLaw_factor (hβ : 0 < β) (u : P.Outer hS) (b : Fin n → Region S S) :
    (referenceLaw hβ.le h).toMeasure.map (P.split hS) {(u,b)} =
      ((referenceLaw hβ.le h).toMeasure.map (P.split hS)).fst {u} *
        ∏ i, localKernel hβ S (P.interface hS hV i u) {b i} :=
  Label.referenceLaw_factor hβ h (P.split hS) (P.interface hS hV)
    (P.regionWeight_factor hS hV h β) u b

theorem referenceLaw_split (hβ : 0 < β) :
    (referenceLaw hβ.le h).toMeasure.map (P.split hS) =
      ((referenceLaw hβ.le h).toMeasure.map (P.split hS)).fst ⊗ₘ
        blockKernel (localKernel hβ S) (P.interface hS hV) := by
  have := P.countable_split hS
  apply Measure.ext_of_singleton
  rintro ⟨u,b⟩
  rw [blockKernel_singleton]
  exact P.referenceLaw_factor hS hV h hβ u b

end Placement

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
