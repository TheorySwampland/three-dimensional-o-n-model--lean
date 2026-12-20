module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Bridge

/-! Among three distinct marked edges one lies between the other two,
continuity/scalar-phase §4.4. Otherwise deleting the three edges produces
three distinct infinite leaves. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Bridge

variable {G : SimpleGraph Site} {a b c d x y : Site}

private theorem leaf (h : Mark G a b) (h' : Mark G c d) (h'' : Mark G x y)
    (h₁₂ : s(a,b) ≠ s(c,d)) (h₃₁ : s(x,y) ≠ s(a,b))
    (hr : G.Reachable a c) (hs : (G.deleteEdges {s(a,b)}).Reachable c x)
    {F : Set (Sym2 Site)} (he : s(a,b) ∈ F)
    (hf : ∀ e ∈ F, e = s(a,b) ∨ e = s(c,d) ∨ e = s(x,y)) :
    ∃ o p, s(o,p) = s(a,b) ∧ InfiniteAt (G.deleteEdges F) o ∧
      ∀ u v, s(u,v) = s(c,d) → ¬ (G.deleteEdges F).Reachable o u := by
  have hc := h'.other_adj h₁₂.symm
  have hx := h''.other_adj h₃₁
  have hside (u v : Site) (hm : s(u,v) ∈ F) (hn : s(u,v) ≠ s(a,b)) :
      (G.deleteEdges {s(a,b)}).Reachable c u := by
    rcases (hf _ hm).resolve_left hn with he' | he'
    · exact other_end .rfl hc he'
    · exact other_end hs hx he'
  obtain ⟨i, o, hei, _, hno, ho⟩ := h.outer hr F hside
  have hle : G.deleteEdges F ≤ G.deleteEdges {s(a,b)} :=
    SimpleGraph.deleteEdges_anti (Set.singleton_subset_iff.mpr he)
  exact ⟨o, i, Sym2.eq_swap.trans hei, ho, fun _ _ eu p =>
    hno ((p.mono hle).trans (other_end .rfl hc eu).symm)⟩

theorem Mark.middle (h : Mark G a b) (h' : Mark G c d) (h'' : Mark G x y)
    (h₁₂ : s(a,b) ≠ s(c,d)) (h₂₃ : s(c,d) ≠ s(x,y)) (h₃₁ : s(x,y) ≠ s(a,b))
    (hu : ∀ v w, InfiniteAt G v → InfiniteAt G w → G.Reachable v w)
    (hf : ∀ F : Finset (Sym2 Site), ¬ ∃ u : Fin 3 → Site,
      (∀ k, InfiniteAt (G.deleteEdges (F : Set _)) (u k)) ∧
      ∀ k l, k ≠ l → ¬ (G.deleteEdges (F : Set _)).Reachable (u k) (u l)) :
    ¬ (G.deleteEdges {s(x,y)}).Reachable a c ∨
    ¬ (G.deleteEdges {s(a,b)}).Reachable c x ∨
    ¬ (G.deleteEdges {s(c,d)}).Reachable x a := by
  classical
  by_contra! hn
  let F : Finset (Sym2 Site) := {s(a,b), s(c,d), s(x,y)}
  have mem (e : Sym2 Site) : e ∈ (F : Set _) ↔ e = s(a,b) ∨ e = s(c,d) ∨ e = s(x,y) := by
    simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨u, u', heu, hiu, huv⟩ := leaf h h' h'' h₁₂ h₃₁
    (hu _ _ h.infinite h'.infinite) hn.2.1 ((mem _).mpr (.inl rfl)) (fun e => (mem e).mp)
  obtain ⟨v, v', hev, hiv, hvw⟩ := leaf h' h'' h h₂₃ h₁₂
    (hu _ _ h'.infinite h''.infinite) hn.2.2 ((mem _).mpr (.inr (.inl rfl)))
    (fun e he => or_assoc.mp (Or.symm ((mem e).mp he)))
  obtain ⟨w, w', hew, hiw, hwu⟩ := leaf h'' h h' h₃₁ h₂₃
    (hu _ _ h''.infinite h.infinite) hn.1 ((mem _).mpr (.inr (.inr rfl)))
    (fun e he => Or.symm (or_assoc.mpr ((mem e).mp he)))
  exact no_three (hf F) hiu hiv hiw (huv v v' hev) (hvw w w' hew) (hwu u u' heu)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
