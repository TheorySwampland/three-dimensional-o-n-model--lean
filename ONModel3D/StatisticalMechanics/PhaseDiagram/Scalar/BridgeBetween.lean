module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Bridge

/-! Deleting two marked bridges leaves a finite middle component
whose only outgoing edges are the two bridges, continuity/scalar-phase §4.4. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Bridge

variable {G : SimpleGraph Site} {a b c d : Site}

private theorem split_ends {i o : Site} {S : Finset Site}
    (he : s(i,o) = s(a,b)) (hi : i ∈ S) (ho : o ∉ S) : a ∈ S ↔ b ∉ S := by
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hi, ho]

theorem Mark.between (h : Mark G a b) (h' : Mark G c d) (hne : s(a,b) ≠ s(c,d))
    (hu : ∀ x y, InfiniteAt G x → InfiniteAt G y → G.Reachable x y)
    (hf : ∀ F : Finset (Sym2 Site), ¬ ∃ u : Fin 3 → Site,
      (∀ k, InfiniteAt (G.deleteEdges (F : Set _)) (u k)) ∧
      ∀ k l, k ≠ l → ¬ (G.deleteEdges (F : Set _)).Reachable (u k) (u l)) :
    ∃ S : Finset Site, (a ∈ S ↔ b ∉ S) ∧ (c ∈ S ↔ d ∉ S) ∧
      ∀ u v, G.Adj u v → u ∈ S → v ∉ S → s(u,v) = s(a,b) ∨ s(u,v) = s(c,d) := by
  classical
  let F : Finset (Sym2 Site) := {s(a,b), s(c,d)}
  let H := G.deleteEdges (F : Set _)
  let E := G.deleteEdges {s(a,b)}
  let K := G.deleteEdges {s(c,d)}
  have hE : H ≤ E := SimpleGraph.deleteEdges_anti (Set.singleton_subset_iff.mpr (by simp [F]))
  have hK : H ≤ K := SimpleGraph.deleteEdges_anti (Set.singleton_subset_iff.mpr (by simp [F]))
  have hac := hu a c h.infinite h'.infinite
  have hc : E.Adj c d := h'.other_adj hne.symm
  have ha : K.Adj a b := h.other_adj hne
  have mem (u v : Site) : s(u,v) ∈ (F : Set _) ↔ s(u,v) = s(a,b) ∨ s(u,v) = s(c,d) := by
    simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨i, o, hei, hi, hno, ho⟩ := h.outer hac (F : Set _)
    (fun u v hm hn => other_end .rfl hc ((mem u v).mp hm |>.resolve_left hn))
  obtain ⟨j, q, hej, hj, hnq, hq⟩ := h'.outer hac.symm (F : Set _)
    (fun u v hm hn => other_end .rfl ha ((mem u v).mp hm |>.resolve_right hn))
  have hoi : ¬ H.Reachable o i := fun p => hno ((p.mono hE).trans hi)
  have hqj : ¬ H.Reachable q j := fun p => hnq ((p.mono hK).trans hj)
  have hqo : ¬ H.Reachable q o := fun p =>
    hnq ((p.mono hK).trans (other_end .rfl ha (Sym2.eq_swap.trans hei)).symm)
  have hij : H.Reachable i j := by
    have hji : K.Reachable j i := other_end hj ha hei
    have hcut : K.deleteEdges {s(i,o)} = H := by
      unfold K H
      rw [SimpleGraph.deleteEdges_deleteEdges, hei]
      congr 1
      ext e
      simp only [Set.mem_union, Set.mem_singleton_iff, F, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, or_comm]
    have hs := reach_split hji.symm o
    rw [hcut] at hs
    exact hs.resolve_right fun p => hno ((p.mono hE).trans (other_end .rfl hc hej).symm)
  have hiq : ¬ H.Reachable i q := fun p => hqj (p.symm.trans hij)
  have hfin : Set.Finite {v | H.Reachable i v} := by
    by_contra hn
    exact no_three (hf F) ho hn hq hoi hiq hqo
  refine ⟨hfin.toFinset, split_ends hei ?_ ?_, split_ends hej ?_ ?_, ?_⟩
  · exact hfin.mem_toFinset.mpr SimpleGraph.Reachable.rfl
  · exact fun p => hoi (SimpleGraph.Reachable.symm (hfin.mem_toFinset.mp p))
  · exact hfin.mem_toFinset.mpr hij
  · exact fun p => hiq (hfin.mem_toFinset.mp p)
  · intro u v huv hu' hv
    apply (mem u v).mp
    by_contra he
    have p : H.Reachable i u := hfin.mem_toFinset.mp hu'
    exact hv (hfin.mem_toFinset.mpr (p.trans (SimpleGraph.deleteEdges_adj.mpr ⟨huv, he⟩).reachable))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
