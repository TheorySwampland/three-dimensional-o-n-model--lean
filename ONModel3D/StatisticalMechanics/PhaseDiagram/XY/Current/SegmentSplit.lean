module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentCharge
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentLaw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentOrient
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Set

/-! Split the orientations of a diagram with two marked vertices into
one free bit per closed loop or same-mark segment and one constrained bit
per connecting segment. The latter is read at the tip on the first mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment.Diagram

open Function MeasureTheory
open scoped Classical

variable {H : Type} (G : Diagram H) (P : G.Tip → Prop)

section Split

variable [Finite H]

abbrev Other := ↥((Set.range (G.crossingPiece P))ᶜ : Set G.Piece)

def splitPiece : G.Crossing P ⊕ G.Other P ≃ G.Piece :=
  ((Equiv.ofInjective _ (G.crossingPiece_injective P)).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl _)

def representative : G.Piece → H :=
  Function.extend (G.crossingPiece P) (fun x => x.val.val)
    (fun c => Classical.choose (G.piece_surjective c))

theorem representative_crossing (x : G.Crossing P) :
    G.representative P (G.crossingPiece P x) = x.val.val :=
  (G.crossingPiece_injective P).extend_apply (fun t => t.val.val)
    (fun c => Classical.choose (G.piece_surjective c)) x

theorem representative_piece (c : G.Piece) : G.piece (G.representative P c) = c := by
  by_cases hc : c ∈ Set.range (G.crossingPiece P)
  · obtain ⟨x,rfl⟩ := hc
    rw [G.representative_crossing]
    rfl
  · rw [representative,Function.extend_apply' _ _ _ hc]
    exact Classical.choose_spec (G.piece_surjective c)

def splitOrientation : G.Orientation ≃ (G.Crossing P → Bool) × (G.Other P → Bool) :=
  (G.valuesEquiv (G.representative P) (G.representative_piece P) G.reference).trans
    (((G.splitPiece P).symm.arrowCongr (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _))

theorem splitOrientation_fst (a : G.Orientation) :
    (G.splitOrientation P a).1 = G.read P a := by
  funext x
  change a.val (G.representative P (G.crossingPiece P x)) = a.val x.val.val
  rw [G.representative_crossing]

end Split

variable [Fintype H]

abbrev Sector (q : ℤ) := {a : G.Orientation // G.charge P a = q}

/-- An equivalence of the actual signed sector with the two independent
parts of the counting formula. The second mark has charge `-q`. -/
def sectorEquiv (q : ℤ) :
    G.Sector P q ≃ (G.Other P → Bool) × ↥(orientations (G.Crossing P) q) := by
  let e := (G.splitOrientation P).subtypeEquiv (p := fun a => G.charge P a = q)
    (q := fun b => b.1 ∈ orientations (G.Crossing P) q)
    (fun a => by rw [G.splitOrientation_fst,mem_orientations,G.charge_eq_divergence])
  exact e.trans (Equiv.prodSubtypeFstEquivSubtypeProd.trans (Equiv.prodComm _ _))

theorem sector_card (q : ℤ) :
    Fintype.card (G.Sector P q) =
      2 ^ Fintype.card (G.Other P) * (orientations (G.Crossing P) q).card := by
  rw [Fintype.card_congr (G.sectorEquiv P q),Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_coe]

theorem sector_nonempty (q : ℤ) :
    Nonempty (G.Sector P q) ↔ (orientations (G.Crossing P) q).Nonempty := by
  constructor
  · rintro ⟨a⟩
    exact ⟨_,((G.sectorEquiv P q) a).2.property⟩
  · rintro ⟨b,hb⟩
    exact ⟨(G.sectorEquiv P q).symm (fun _ => false,⟨b,hb⟩)⟩

theorem sector_zero_nonempty :
    Nonempty (G.Sector P 0) ↔ Fintype.card (G.Crossing P) % 2 = 0 :=
  (G.sector_nonempty P 0).trans (zero_nonempty _)

theorem sector_four_nonempty :
    Nonempty (G.Sector P 4) ↔
      Fintype.card (G.Crossing P) % 2 = 0 ∧ 4 ≤ Fintype.card (G.Crossing P) :=
  (G.sector_nonempty P 4).trans (four_nonempty _)

theorem sector_weight (q : ℤ) (w : ℝ) :
    (∑ _a : G.Sector P q, w) =
      w * 2 ^ Fintype.card (G.Other P) * (orientations (G.Crossing P) q).card :=
  sum_of_orientation_equiv (G.sectorEquiv P q) w

section Law

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
  {D : ι → Type} [∀ i, Fintype (D i)]

/-- The sector comparison for any countable family of numbered diagrams.
The given atom law is obtained by summing over balanced orientations. -/
theorem sector_estimate (μ : Measure ι) [IsFiniteMeasure μ] (d : ∀ i, Diagram (D i))
    (p : ∀ i, (d i).Tip → Prop) (w : ι → ℝ)
    (hzero : ∀ i, μ.real {i} = ∑ _a : (d i).Sector (p i) 0, w i)
    {q : ℤ} (hq : q = 4 ∨ q = -4) {c : ℝ}
    (hfour : HasSum (fun i => ∑ _a : (d i).Sector (p i) q, w i) c) :
    c = (∫ i, ratio (Fintype.card ((d i).Crossing (p i))) ∂μ) ∧
      c ≤ μ.real {i | 4 ≤ Fintype.card ((d i).Crossing (p i))} :=
  fourth_estimate_of_equiv μ (fun i => (d i).Crossing (p i)) (fun i => (d i).Other (p i)) w
    (T := fun i => (d i).Sector (p i) 0) (U := fun i => (d i).Sector (p i) q) hq
    (fun i => (d i).sectorEquiv (p i) 0) (fun i => (d i).sectorEquiv (p i) q) hzero hfour

end Law
end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment.Diagram
end
