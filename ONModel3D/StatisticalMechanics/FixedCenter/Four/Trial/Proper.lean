module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Activity

/-! The scans and the final pass read every coordinate exactly once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] [DecidableEq T] {R m : ℕ}

variable {V : Test T C R m} {ω : Tape T R} {z : Sample T C}

namespace Test.Valid

variable {i j : Slot T R} {k l : Fin (m+1)} {u v : Position T}

omit [DecidableEq T] in
theorem split_index (d : Index T R m) : (∃ i k, d = start i k) ∨ (∃ u k, d = last u k) := by
  induction d using index_cases
  · exact Or.inl ⟨_,_,rfl⟩
  · exact Or.inr ⟨_,_,rfl⟩

theorem known_pick (hV : V.Valid) {z' : Sample T C}
    (h : ∀ v ∈ V.past ω i z, ∀ c, z (v,c) = z' (v,c)) :
    z ∈ V.pick ω i ↔ z' ∈ V.pick ω i :=
  and_congr_left' (hV.known ω i z z' h).1

variable [DecidableEq C]

theorem proper (hV : V.Valid) (ω : Tape T R) : (V.scheme ω).Proper := by
  refine ⟨hV.measurable_act ω,?_,?_,?_⟩
  · intro d z z' he
    rcases split_index d with ⟨i,k,rfl⟩|⟨u,k,rfl⟩
    · rw [act_start]
      refine hV.known_pick (ω := ω) (i := i) ?_
      intro v hv c
      obtain ⟨j,hj,rfl,hp⟩ := mem_past.mp hv
      exact he _ (prior V (fun l => start_lt.mpr (Or.inl hj)) hp c)
    · rw [act_last,rest]
      refine forall_congr' fun i => imp_congr_right fun _ => not_congr (hV.known_pick (ω := ω) (i := i) ?_)
      intro v hv c
      obtain ⟨j,_,rfl,hp⟩ := mem_past.mp hv
      exact he _ (prior V (fun l => start_lt_last j u l k) hp c)
  · intro d z hd h
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    have h' := Finset.mem_filter.mp hj
    exact h'.2.1.ne (hV.active_unique h'.2.2 hd he)

  · rintro z ⟨v,c⟩
    obtain ⟨k,rfl⟩ := V.axes.surjective c
    by_cases h : ∃ i, V.place i = v ∧ z ∈ V.pick ω i
    · obtain ⟨i,rfl,hi⟩ := h
      exact ⟨start i k,hi,rfl⟩
    · obtain ⟨u,rfl⟩ := (Fintype.equivFin (Vertex T)).symm.surjective v
      exact ⟨last u k,fun i hi h' => h ⟨i,hi,h'⟩,rfl⟩

theorem first_past (V : Test T C R m) {κ : Vertex T × C}
    (hκ : κ ∈ (V.scheme ω).past (start i 0) z) :
    κ.1 ∈ V.past ω i z := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hκ
  obtain ⟨_,hl,ha⟩ := Finset.mem_filter.mp hj
  rcases split_index j with ⟨j,k,rfl⟩|⟨u,k,rfl⟩
  · have hj : j < i := (start_lt.mp hl).resolve_right fun h => (Fin.not_lt_zero _ h.2)
    exact mem_past.mpr ⟨j,hj,rfl,ha⟩
  · exact (not_lt_of_ge (start_lt_last i u 0 k).le hl).elim

end Test.Valid

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
