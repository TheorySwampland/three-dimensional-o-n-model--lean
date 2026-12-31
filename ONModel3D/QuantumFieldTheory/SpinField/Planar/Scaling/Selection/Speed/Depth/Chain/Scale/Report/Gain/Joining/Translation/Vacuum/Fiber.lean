module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Layer

/-! A single coarse label represents a mutually conflicting fiber. Its insertion keeps exactly those other labels allowed by the coarse gas. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I J A : Type*} [CommSemiring A] {G : Gas I} {H : Gas J}
    {S : Finset I} {π : I → J}

/-- The projection to a parent support determines the entire exclusion graph. -/
def Projects (G : Gas I) (H : Gas J) (S : Finset I) (π : I → J) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, G.clash i j ↔ H.clash (π i) (π j)

def over (S : Finset I) (π : I → J) (T : Finset J) := S.filter fun i => π i ∈ T

def fiber (S : Finset I) (π : I → J) (y : J) := S.filter fun i => π i = y

def fold (S : Finset I) (π : I → J) (V : I → A) (y : J) := ∑ i ∈ fiber S π y, V i

theorem Projects.avoid (h : Projects G H S π) (T : Finset J) {y : J} {i : I}
    (hi : i ∈ fiber S π y) {P : Finset I} (hp : P ⊆ fiber S π y) :
    G.avoid (P ∪ over S π T) {i} = over S π (H.avoid T {y}) := by
  obtain ⟨hs,hy⟩ := mem_filter.mp hi
  ext j
  simp only [Gas.avoid,over,mem_filter,mem_union,mem_singleton,forall_eq]
  constructor
  · rintro ⟨hc,hn⟩
    rcases hc with hj|⟨hj,ht⟩
    · obtain ⟨hu,hv⟩ := mem_filter.mp (hp hj)
      exact (hn ((h j hu i hs).mpr (by rw [hv,hy]; exact H.self _))).elim
    exact ⟨hj,ht,fun he => hn ((h j hj i hs).mpr (by rwa [hy]))⟩
  rintro ⟨hj,ht,he⟩
  exact ⟨.inr ⟨hj,ht⟩,fun hc => he (hy ▸ (h j hj i hs).mp hc)⟩

theorem Projects.insert_fiber (h : Projects G H S π) (V : I → A) {T : Finset J} {y : J}
    (hy : y ∉ T) {P : Finset I} (hp : P ⊆ fiber S π y) :
    G.partition V (P ∪ over S π T) = G.partition V (over S π T) +
      (∑ i ∈ P, V i) * G.partition V (over S π (H.avoid T {y})) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i P hi ih =>
    have ha := hp (mem_insert_self ..)
    have hb := (insert_subset_iff.mp hp).2
    have hd : i ∉ P ∪ over S π T := by
      refine notMem_union.mpr ⟨hi,fun hc => hy ?_⟩
      exact (mem_filter.mp ha).2 ▸ (mem_filter.mp hc).2
    rw [insert_union,G.insert_eq V hd,h.avoid T ha hb,ih hb,sum_insert hi,add_mul,
      add_comm (V i * _),add_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
