module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BranchInfinite
import Mathlib.Tactic.FinCases

/-! The two sides of a marked bridge in continuity/scalar-phase §4.4.
The side facing away from the other deleted edges remains infinite. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

variable {G : SimpleGraph Site} {a b c d x y : Site}

def Mark (G : SimpleGraph Site) (x y : Site) : Prop :=
  G.Adj x y ∧ InfiniteAt (G.deleteEdges {s(x,y)}) x ∧
    InfiniteAt (G.deleteEdges {s(x,y)}) y ∧ ¬ (G.deleteEdges {s(x,y)}).Reachable x y

theorem Mark.symm (h : Mark G a b) : Mark G b a := by
  rw [Mark, Sym2.eq_swap (a := b) (b := a)]
  exact ⟨h.1.symm, h.2.2.1, h.2.1, fun h' => h.2.2.2 h'.symm⟩

theorem Mark.infinite (h : Mark G a b) : InfiniteAt G a :=
  h.2.1.mono (SimpleGraph.deleteEdges_le _)

namespace Bridge

theorem reach_split (h : G.Reachable a x) (b : Site) :
    (G.deleteEdges {s(a,b)}).Reachable a x ∨ (G.deleteEdges {s(a,b)}).Reachable b x := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .inl .rfl
  | @tail u v _ huv ih =>
    by_cases he : s(u,v) = s(a,b)
    · rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact .inr .rfl
      · exact .inl .rfl
    have h' : (G.deleteEdges {s(a,b)}).Adj u v :=
      SimpleGraph.deleteEdges_adj.mpr ⟨huv, he⟩
    exact ih.imp (fun h => h.trans h'.reachable) (fun h => h.trans h'.reachable)

theorem other_end (h : G.Reachable x c) (hcd : G.Adj c d)
    (he : s(a,b) = s(c,d)) : G.Reachable x a := by
  rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact h
  · exact h.trans hcd.reachable

theorem no_three (hn : ¬ ∃ f : Fin 3 → Site, (∀ k, InfiniteAt G (f k)) ∧
    ∀ k l, k ≠ l → ¬ G.Reachable (f k) (f l))
    (ha : InfiniteAt G a) (hb : InfiniteAt G b) (hc : InfiniteAt G c)
    (hab : ¬ G.Reachable a b) (hbc : ¬ G.Reachable b c) (hca : ¬ G.Reachable c a) : False := by
  let f (k : Fin 3) := if k = 0 then a else if k = 1 then b else c
  refine hn ⟨f, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp [f, ha, hb, hc]
  · have hba : ¬ G.Reachable b a := fun h => hab h.symm
    have hcb : ¬ G.Reachable c b := fun h => hbc h.symm
    have hac : ¬ G.Reachable a c := fun h => hca h.symm
    intro k l hkl
    fin_cases k <;> fin_cases l <;>
      first | exact (hkl rfl).elim | exact hab | exact hbc | exact hca | exact hba |
        exact hcb | exact hac

end Bridge

theorem Mark.other_adj (h : Mark G c d) (hne : s(c,d) ≠ s(a,b)) :
    (G.deleteEdges {s(a,b)}).Adj c d :=
  SimpleGraph.deleteEdges_adj.mpr ⟨h.1, hne⟩

theorem Mark.outer (h : Mark G a b) (hr : G.Reachable a c) (F : Set (Sym2 Site))
    (hf : ∀ u v, s(u,v) ∈ F → s(u,v) ≠ s(a,b) → (G.deleteEdges {s(a,b)}).Reachable c u) :
    ∃ i o, s(i,o) = s(a,b) ∧ (G.deleteEdges {s(a,b)}).Reachable i c ∧
      ¬ (G.deleteEdges {s(a,b)}).Reachable o c ∧ InfiniteAt (G.deleteEdges F) o := by
  let E := G.deleteEdges {s(a,b)}
  obtain ⟨i, o, he, hi, ho, hinf⟩ : ∃ i o, s(i,o) = s(a,b) ∧ E.Reachable i c ∧
      ¬ E.Reachable o c ∧ InfiniteAt E o := by
    rcases Bridge.reach_split hr b with ha | hb
    · exact ⟨a, b, rfl, ha, fun h' => h.2.2.2 (ha.trans h'.symm), h.2.2.1⟩
    · exact ⟨b, a, Sym2.eq_swap, hb, fun h' => h.2.2.2 (h'.trans hb.symm), h.2.1⟩
  refine ⟨i, o, he, hi, ho, Set.Infinite.mono ?_ hinf⟩
  intro z hz
  change E.Reachable o z at hz
  rw [SimpleGraph.reachable_iff_reflTransGen] at hz
  induction hz with
  | refl => exact SimpleGraph.Reachable.rfl
  | @tail u v hpath huv ih =>
    obtain ⟨hadj, hne⟩ := SimpleGraph.deleteEdges_adj.mp huv
    have hnot : s(u,v) ∉ F := fun hu =>
      ho (((SimpleGraph.reachable_iff_reflTransGen _ _).mpr hpath).trans (hf u v hu hne).symm)
    exact SimpleGraph.Reachable.trans ih (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hnot⟩).reachable

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
