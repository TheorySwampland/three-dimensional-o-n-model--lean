module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Order

/-! Before each decision the rows read in earlier rounds are included in the scheme's past. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] [DecidableEq T] {R m : ℕ}

variable {V : Test T C R m} {ω : Tape T R} {z : Sample T C}

namespace Test.Valid

variable {i j : Slot T R} {k l : Fin (m+1)} {u v : Position T}

theorem picked_once (hV : V.Valid) (hp : z ∈ V.pick ω i) (hq : z ∈ V.pick ω j)
    (h : V.place i = V.place j) : i = j :=
  hV.unique ω z i j h hp.1 hq.1

theorem active_unique (hV : V.Valid) {d d' : Index T R m}
    (hd : z ∈ (V.scheme ω).act d) (hd' : z ∈ (V.scheme ω).act d')
    (he : (V.scheme ω).coord d = (V.scheme ω).coord d') : d = d' := by
  induction d using index_cases <;> induction d' using index_cases <;>
    simp only [act_start,act_last,coord_start,coord_last,Prod.mk.injEq] at hd hd' he
  · rw [hV.picked_once hd hd' he.1, V.axes.injective he.2]
  · exact (hd' _ he.1 hd).elim
  · exact (hd _ he.1.symm hd').elim
  · rw [vertex_injective he.1,V.axes.injective he.2]

theorem measurable_pick (hV : V.Valid) (ω : Tape T R) (i : Slot T R) :
    MeasurableSet (V.pick ω i) :=
  (hV.measurable ω i).inter (MeasurableSet.const _)

theorem measurable_act (hV : V.Valid) (ω : Tape T R) (d : Index T R m) :
    MeasurableSet ((V.scheme ω).act d) := by
  induction d using index_cases
  · exact hV.measurable_pick ω _
  · rename_i i k
    rw [act_last,rest]
    simp only [Set.ofPred_forall]
    exact .iInter fun j => .iInter fun _ => (hV.measurable_pick ω j).compl

theorem prior [DecidableEq C] (V : Test T C R m) {d : Index T R m} (h : ∀ k, start i k < d)
    (hp : z ∈ V.pick ω i) (c : C) :
    (V.place i,c) ∈ (V.scheme ω).past d z := by
  obtain ⟨k,rfl⟩ := V.axes.surjective c
  exact Finset.mem_image.mpr ⟨start i k,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h k,hp⟩,rfl⟩

end Test.Valid

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
