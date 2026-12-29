module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Join
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The two support variables and their doubled window can be
integrated as ordinary configurations. The removed diagonals need no
assumption on the integrand. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response


open MeasureTheory Filter
open Angular.Lattice QFTInfra.Foundation
open scoped Topology


theorem two_preserving : MeasurePreserving Angular.two volume volume := by
  convert (volume_preserving_finTwoArrow (Point 2)).symm _ using 1
  funext p i
  fin_cases i <;> rfl

theorem two_embedding : MeasurableEmbedding Angular.two := by
  refine two_preserving.measurable.measurableEmbedding ?_
  intro p q h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

theorem four_preserving : MeasurePreserving Angular.four volume volume := by
  have h : MeasurePreserving (Prod.map two two) volume volume := two_preserving.prod two_preserving
  convert (Stress.Shear.Net.Window.append_volume (n := 2) (m := 2)).comp h using 1
  funext p i
  fin_cases i <;> rfl

theorem four_embedding : MeasurableEmbedding Angular.four := by
  refine four_preserving.measurable.measurableEmbedding ?_
  intro p q h
  exact Prod.ext (Prod.ext (congrFun h 0) (congrFun h 1)) (Prod.ext (congrFun h 2) (congrFun h 3))

variable {H : Type} [NormedAddCommGroup H]

private theorem erase_indicator {X : Type} {S : Set X} {g : X → H}
    (h : ∀ x, x ∉ S → g x = 0) : S.indicator g = g := by
  funext x
  by_cases hx : x ∈ S
  · exact Set.indicator_of_mem hx _
  exact (Set.indicator_of_notMem hx _).trans (h x hx).symm

theorem site_integrable (Z : Zone) (F : Config 2 2 → H)
    (h : ∀ u : Location, u ∉ Z.site → F (two u) = 0) :
    IntegrableOn (fun u => F (two u)) Z.site ↔ Integrable F := by
  rw [← integrable_indicator_iff Z.site_compact.measurableSet,erase_indicator h]
  exact two_preserving.integrable_comp_emb two_embedding

theorem clear_integrable (Z : Zone) (F : Config 2 4 → H)
    (h : ∀ u : Location × Location, u ∉ Z.square → F (four u) = 0) :
    IntegrableOn (fun u => F (four u)) Z.clear ↔ Integrable F := by
  rw [IntegrableOn,Measure.restrict_congr_set Z.clear_ae,← IntegrableOn,
    ← integrable_indicator_iff Z.square_compact.measurableSet,erase_indicator h]
  exact four_preserving.integrable_comp_emb four_embedding

variable [NormedSpace ℝ H]

theorem site_integral (Z : Zone) (F : Config 2 2 → H)
    (h : ∀ u : Location, u ∉ Z.site → F (two u) = 0) :
    (∫ u in Z.site, F (two u)) = ∫ z, F z := by
  rw [← integral_indicator Z.site_compact.measurableSet,erase_indicator h]
  exact two_preserving.integral_comp two_embedding F

theorem clear_integral (Z : Zone) (F : Config 2 4 → H)
    (h : ∀ u : Location × Location, u ∉ Z.square → F (four u) = 0) :
    (∫ u in Z.clear, F (four u)) = ∫ z, F z := by
  rw [Measure.restrict_congr_set Z.clear_ae,← integral_indicator Z.square_compact.measurableSet,
    erase_indicator h]
  exact four_preserving.integral_comp four_embedding F

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
