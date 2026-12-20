module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Box
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Graph
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.RevealBoxBound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Spread

/-! Label the crossing bonds separately and pin every exterior site to
the positive sign. See continuity/scalar-variance/finite.md, lines 19–45. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open ConstructiveQFT.Model.Ising3D.ScalingLimit (BoxConfig)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (monomial)

abbrev Bits (l : ℕ) := ↥(bonds l) → Bool

variable {l : ℕ}

def edges (D : Bits l) : Set LatticeBond :=
  {e | ∃ h : e ∈ bonds l, D ⟨e,h⟩ = true}

def sourced (D : Bits l) (x y : Site) : Prop :=
  ∀ η : BoxConfig l, monomial (atom l x + atom l y) η *
    (∏ e : ↥(bonds l), if D e then monomial (term l e.val) η else 1) = 1

def openGraph (D F ω : Bits l) : SimpleGraph Site := graph (edges D ∪ edges F ∪ edges ω)

def ghost (D F ω : Bits l) : Set Site :=
  Reveal.cluster (openGraph D F ω) (box l : Set Site)ᶜ

theorem mem_edges {D : Bits l} {e : ↥(bonds l)} : e.val ∈ edges D ↔ D e = true :=
  ⟨fun ⟨_,h⟩ => h, fun h => ⟨e.property,h⟩⟩

theorem graph_le_openGraph (D F ω : Bits l) : graph (edges D) ≤ openGraph D F ω :=
  graph_mono fun _ h => .inl (.inl h)

theorem openGraph_open (D F ω : Bits l) (e : ↥(bonds l)) (he : ω e = true) :
    (openGraph D F ω).Adj e.val.1 (target e.val) :=
  graph_mem_iff.mpr (.inr (mem_edges.mpr he))

theorem openGraph_changes (D F : Bits l) : Reveal.Changes (openGraph D F) := by
  intro ω τ u v h
  obtain ⟨e, he, hv⟩ := graph_adj.mp h
  rcases he with hf | ⟨hb,ho⟩
  · exact .inl (graph_adj.mpr ⟨e, .inl hf, hv⟩)
  · cases ht : τ ⟨e,hb⟩ with
    | false => exact .inr ⟨⟨e,hb⟩, ho, ht, hv.imp And.left And.right⟩
    | true => exact .inl (graph_adj.mpr ⟨e, .inr ⟨hb,ht⟩, hv⟩)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
