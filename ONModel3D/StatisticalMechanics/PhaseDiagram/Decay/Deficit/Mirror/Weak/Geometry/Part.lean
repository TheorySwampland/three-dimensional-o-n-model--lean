module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box.End
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Merge.Marks

/-! A proper cluster of labels meets both sides of at least one linked part, deficit-mirror.md L11. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry

open Finset


variable {f n : ℕ} {D : Finset (Tag f n)} {P : Finset (Endpoint f n)}
    {U : Finset ↥D}

def labels (U : Finset ↥D) := U.map (Function.Embedding.subtype (· ∈ D))

def side (U : Finset ↥D) (P : Finset (Endpoint f n)) :=
  univ.filter fun i : ↥P => i.val.1 ∈ labels U

theorem mem_labels (a : Tag f n) (ha : a ∈ D) :
    a ∈ labels U ↔ (⟨a,ha⟩ : ↥D) ∈ U := by
  refine ⟨fun h => ?_,fun h => mem_map.mpr ⟨⟨a,ha⟩,h,rfl⟩⟩
  obtain ⟨i,hi,he⟩ := mem_map.mp h
  exact (show i = ⟨a,ha⟩ from Subtype.ext he) ▸ hi

theorem mem_side {i : ↥P} : i ∈ side U P ↔ i.val.1 ∈ labels U := by simp [side]

theorem sub_labels (U : Finset ↥D) : labels U ⊆ D := by
  intro a ha
  obtain ⟨i,-,rfl⟩ := mem_map.mp ha
  exact i.property

/-- This part contains an endpoint with label in the cluster and an endpoint outside. -/
def Meets (U : Finset ↥D) (P : Finset (Endpoint f n)) :=
  (side U P).Nonempty ∧ ∃ i : ↥P, i ∉ side U P

theorem meets (hD : 2 < #D) (hU : U.Nonempty) (hs : #U ≤ 2)
    {π : Finpartition (Box.ends D)} (hπ : Linked Prod.fst D π.parts) :
    ∃ P ∈ π.parts, Meets U P := by
  by_contra hn
  have he : labels U = D := by
    refine hπ _ (sub_labels U) hU.map fun P hP => ?_
    by_cases hi : (side U P).Nonempty
    · left
      intro a ha
      exact mem_over.mpr ((mem_side (i := ⟨a,ha⟩)).mp
        (by_contra fun h => hn ⟨P,hP,hi,⟨a,ha⟩,h⟩))
    right
    intro a ha
    refine mem_over.mpr (mem_sdiff.mpr ⟨mem_over.mp (π.subset hP ha),fun h => ?_⟩)
    exact hi ⟨⟨a,ha⟩,mem_side.mpr h⟩
  have h : #U = #D := (card_map _).symm.trans (congrArg Finset.card he)
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry
end
