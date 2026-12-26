module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Order

/-! Orders of arbitrary subsets, including the empty order. The first index
gives the decomposition used by the coloured contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour

open Finset MeasureTheory Filter
open Fat
open Mass (tours)
open scoped ComplexConjugate
open scoped Classical ENNReal Topology


variable {V : Type} {S T : Finset V} {l : List V}

/-- All lists of distinct indices in a finite set. -/
def routes (S : Finset V) := S.powerset.biUnion fun T => tours T.card T

theorem tour_set (h : l ∈ tours T.card T) : l.toFinset = T := by
  ext v
  rw [List.mem_toFinset, ((mem_tours_iff rfl).mp h).2]

theorem mem_routes : l ∈ routes S ↔ l.Nodup ∧ ∀ v ∈ l, v ∈ S := by
  rw [routes, mem_biUnion]
  constructor
  · rintro ⟨T, hT, hl⟩
    obtain ⟨hp, hs⟩ := (mem_tours_iff rfl).mp hl
    exact ⟨hp, fun v hv => mem_powerset.mp hT ((hs v).mp hv)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨l.toFinset, mem_powerset.mpr fun v hv => hs v (List.mem_toFinset.mp hv),
      (mem_tours_iff rfl).mpr ⟨hp, fun _ => List.mem_toFinset.symm⟩⟩

theorem sum_routes {M : Type*} [AddCommMonoid M] (S : Finset V) (F : List V → M) :
    ∑ l ∈ routes S, F l = ∑ T ∈ S.powerset, ∑ l ∈ tours T.card T, F l := by
  rw [routes, sum_biUnion]
  exact fun _ _ _ _ h => disjoint_left.mpr fun l hl hl' =>
    h ((tour_set hl).symm.trans (tour_set hl'))

theorem routes_cons : routes S =
    insert [] (S.biUnion fun v => (routes (S.erase v)).image (List.cons v)) := by
  ext l
  rw [mem_routes, mem_insert, mem_biUnion]
  cases l with
  | nil => simp
  | cons v l =>
    simp only [List.nodup_cons, List.forall_mem_cons, List.cons_ne_nil, false_or, mem_image,
      List.cons.injEq, mem_routes, mem_erase]
    constructor
    · rintro ⟨⟨hv, hl⟩, hvS, hlS⟩
      exact ⟨v, hvS, l, ⟨hl, fun w hw => ⟨fun h => hv (h ▸ hw), hlS w hw⟩⟩, rfl, rfl⟩
    · rintro ⟨w, hw, t, ⟨ht, hs⟩, rfl, rfl⟩
      exact ⟨⟨fun h => (hs _ h).1 rfl, ht⟩, hw, fun u hu => (hs u hu).2⟩

theorem sum_cons {M : Type*} [AddCommMonoid M] (S : Finset V) (F : List V → M) :
    ∑ l ∈ routes S, F l = F [] + ∑ v ∈ S, ∑ l ∈ routes (S.erase v), F (v :: l) := by
  rw [routes_cons, sum_insert (by simp), sum_biUnion]
  · refine congrArg₂ (· + ·) rfl (sum_congr rfl fun v _ => ?_)
    exact sum_image (fun a _ b _ h => (List.cons.inj h).2)
  · refine fun a _ b _ h => disjoint_left.mpr fun l hl hl' => ?_
    obtain ⟨u, _, rfl⟩ := mem_image.mp hl
    obtain ⟨v, _, hv⟩ := mem_image.mp hl'
    exact h (List.cons.inj hv.symm).1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour
end
