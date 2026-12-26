module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry.Part

/-! Count the disjoint cuts separately on each part of the linked partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry

open Finset


variable {f n : ℕ} {D : Finset (Tag f n)} {P : Finset (Endpoint f n)}
    {U : Finset ↥D}

variable {L S : ℝ} {x : Endpoint f n → Site} {F : Finset (Finset ↥D)}

open scoped Classical in
def through (F : Finset (Finset ↥D)) (P : Finset (Endpoint f n)) :=
  F.filter fun U => Meets U P

theorem assign {π : Finpartition (Box.ends D)} (hπ : Linked Prod.fst D π.parts)
    (hD : 2 < #D) (hs : ∀ U ∈ F, U.Nonempty ∧ #U ≤ 2)
    (hd : (F : Set (Finset ↥D)).PairwiseDisjoint id)
    (hc : ∀ P ⊆ Box.ends D, ∀ U ∈ F, Meets U P →
      Cross (fun i : ↥P => x i) L S (side U P)) :
    ∃ d : Finset (Endpoint f n) → ℕ, #F ≤ ∑ P ∈ π.parts, d P ∧
      ∀ P ∈ π.parts, Marks (fun i : ↥P => x i) L S (d P) := by
  classical
  refine ⟨fun P => #(through F P),?_,fun P hP => ?_⟩
  · simp only [through,card_filter]
    rw [sum_comm,card_eq_sum_ones F]
    refine sum_le_sum fun U hU => ?_
    obtain ⟨P,hP,hM⟩ := meets hD (hs U hU).1 (hs U hU).2 hπ
    rw [← card_filter]
    exact card_pos.mpr ⟨P,mem_filter.mpr ⟨hP,hM⟩⟩
  dsimp only
  rw [← Fintype.card_coe]
  refine marks (fun U : ↥(through F P) => side U.val P) (fun U =>
    hc P (π.subset hP) U.val (mem_filter.mp U.property).1 (mem_filter.mp U.property).2) ?_
  intro V T i hV hT
  have hi : i.val.1 ∈ D := mem_over.mp (π.subset hP i.property)
  apply Subtype.ext
  by_contra hn
  exact disjoint_left.mp (hd (mem_filter.mp V.property).1 (mem_filter.mp T.property).1 hn)
    ((mem_labels _ hi).mp (mem_side.mp hV)) ((mem_labels _ hi).mp (mem_side.mp hT))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry
end
