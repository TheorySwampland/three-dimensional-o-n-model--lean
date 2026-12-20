module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Exterior
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlockSplitInterface

/-! A finite family of exterior observations fits in a fixed site window.
Retain both endpoints of every requested bond and the complete interface
of the block to be resampled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory

variable {S : Finset Site}

def exteriorSites : ExteriorIndex S → Finset Site
  | .inl e => {e.val.1,target e.val}
  | .inr x => {x.val}

def windowSites (F : Finset (ExteriorIndex S)) : Finset Site :=
  neighborhood S ∪ F.biUnion exteriorSites

theorem neighborhood_subset_windowSites (F : Finset (ExteriorIndex S)) :
    neighborhood S ⊆ windowSites F := Finset.subset_union_left

theorem subset_windowSites (F : Finset (ExteriorIndex S)) : S ⊆ windowSites F :=
  (subset_neighborhood S).trans (neighborhood_subset_windowSites F)

variable {F : Finset (ExteriorIndex S)}

theorem exteriorSites_subset {i : ExteriorIndex S} (hi : i ∈ F) :
    exteriorSites i ⊆ windowSites F :=
  fun _ hx => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,hx⟩)

theorem windowSites_bond {e : {e : LatticeBond // e ∉ internalBonds S}}
    (he : Sum.inl e ∈ F) : e.val ∈ internalBonds (windowSites F) := by
  have hs := exteriorSites_subset he
  rw [exteriorSites,Finset.insert_subset_iff,Finset.singleton_subset_iff] at hs
  exact mem_internal.mpr hs

theorem windowSites_site {x : {x : Site // x ∉ S}} (hx : Sum.inr x ∈ F) :
    x.val ∈ windowSites F := exteriorSites_subset hx (Finset.mem_singleton_self x.val)

namespace Placement

variable {Λ U : Finset Site} {n : ℕ}

/-- Projection from the common exterior, before choosing any interior data. -/
def exteriorProjection (F : Finset (ExteriorIndex S)) (P : Placement Λ U (windowSites F) n)
    (i : Fin n) (x : P.Outer (subset_windowSites F)) : ExteriorWindow F
  | ⟨.inl e,he⟩ =>
    x.1 (P.outerBond (subset_windowSites F) i ⟨e.val,windowSites_bond he⟩ e.property)
  | ⟨.inr y,hy⟩ =>
    x.2 (P.outerSite (subset_windowSites F) i ⟨y.val,windowSites_site hy⟩ y.property)

theorem measurable_exteriorProjection (F : Finset (ExteriorIndex S))
    (P : Placement Λ U (windowSites F) n) (i : Fin n) :
    Measurable (P.exteriorProjection F i) := measurable_of_countable _

theorem exteriorProjection_read (F : Finset (ExteriorIndex S))
    (P : Placement Λ U (windowSites F) n) (i : Fin n) (ω : Network) :
    P.exteriorProjection F i (P.split (subset_windowSites F) (readRegion Λ U ω)).1 =
      F.restrict (π := ExteriorValue S) (readExterior S (shiftNetwork (P.shift i) ω)) := by
  funext a
  rcases a with ⟨e,he⟩
  cases e <;> rfl

theorem windowInterface_projection (P : Placement Λ U (windowSites F) n)
    (hF : interfaceFields S ⊆ F) (i : Fin n) (x : P.Outer (subset_windowSites F)) :
    windowInterface hF (P.exteriorProjection F i x) =
      P.interface (subset_windowSites F) (neighborhood_subset_windowSites F) i x := rfl

theorem project_readWindow (F : Finset (ExteriorIndex S))
    (P : Placement Λ U (windowSites F) n) (i : Fin n) (ω : Network) :
    (P.exteriorProjection F i (P.split (subset_windowSites F) (readRegion Λ U ω)).1,
      (P.split (subset_windowSites F) (readRegion Λ U ω)).2 i) =
      readWindow F (shiftNetwork (P.shift i) ω) :=
  Prod.ext (P.exteriorProjection_read F i ω) (P.split_readRegion (subset_windowSites F) ω i)

theorem project_readWindow_map (F : Finset (ExteriorIndex S))
    (P : Placement Λ U (windowSites F) n) (i : Fin n) {μ : Measure Network}
    (hμ : MeasurePreserving (shiftNetwork (P.shift i)) μ μ) :
    (μ.map (readRegion Λ U)).map (fun z =>
      (P.exteriorProjection F i (P.split (subset_windowSites F) z).1,
        (P.split (subset_windowSites F) z).2 i)) = μ.map (readWindow F) := by
  let f := fun z => (P.exteriorProjection F i (P.split (subset_windowSites F) z).1,
    (P.split (subset_windowSites F) z).2 i)
  have he : f ∘ readRegion Λ U = readWindow F ∘ shiftNetwork (P.shift i) :=
    funext (P.project_readWindow F i)
  rw [Measure.map_map (measurable_of_countable f) (measurable_readRegion Λ U),he,
    ← Measure.map_map (measurable_readWindow F) hμ.measurable,hμ.map_eq]

end Placement

theorem exists_window_projection (hF : interfaceFields S ⊆ F) :
    ∃ (V : Finset Site) (hV : neighborhood S ⊆ V),
      ∀ {Λ U : Finset Site} {n : ℕ} (P : Placement Λ U V n),
        ∃ g : Fin n → P.Outer ((subset_neighborhood S).trans hV) → ExteriorWindow F,
          (∀ i ω, let z := P.split ((subset_neighborhood S).trans hV) (readRegion Λ U ω)
                  (g i z.1,z.2 i) = readWindow F (shiftNetwork (P.shift i) ω)) ∧
          (∀ i x, windowInterface hF (g i x) = P.interface ((subset_neighborhood S).trans hV) hV i x) := by
  refine ⟨windowSites F,neighborhood_subset_windowSites F,?_⟩
  intro Λ U n P
  exact ⟨P.exteriorProjection F,P.project_readWindow F,P.windowInterface_projection hF⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
