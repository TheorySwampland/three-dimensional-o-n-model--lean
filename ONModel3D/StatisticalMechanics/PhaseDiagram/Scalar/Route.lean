module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Anchor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Mask

/-! Paths to the two ends of a distinguished bond, using finite observations
which exclude the bond itself. See scalar-phase §5.1. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

def Via (e : LatticeBond) (x y : Site) (n : ℕ) : Set Net :=
  (see e x e.1 n ∩ see e y (target e) n) ∪ (see e x (target e) n ∩ see e y e.1 n)

theorem local_via (e : LatticeBond) (x y : Site) (n : ℕ) :
    Local ((bonds n).erase e) (Via e x y n) := by
  intro ω τ h
  simp only [Via, Set.mem_union, Set.mem_inter_iff, fun u v => local_see e u v n ω τ h]

theorem measurableSet_via (e : LatticeBond) (x y : Site) (n : ℕ) :
    MeasurableSet (Via e x y n) := (local_via e x y n).measurable

theorem via_mono (e : LatticeBond) (x y : Site) : Monotone (Via e x y) :=
  fun _ _ h => Set.union_subset_union
    (Set.inter_subset_inter (see_mono e _ _ h) (see_mono e _ _ h))
    (Set.inter_subset_inter (see_mono e _ _ h) (see_mono e _ _ h))

theorem via_trace {e : LatticeBond} {x y : Site} {n : ℕ} {ω : Net}
    (h : ω ∈ Via e x y n) :
    let G := graph (traceEdges ((bonds n).erase e) ω : Set LatticeBond)
    (G.Reachable x e.1 ∧ G.Reachable y (target e)) ∨
      (G.Reachable x (target e) ∧ G.Reachable y e.1) := by
  dsimp only
  rw [trace_eq]
  exact h

private theorem reach_end {G : SimpleGraph Site} {x y a b : Site} (h : G.Reachable x y) :
    (G.deleteEdges {s(a,b)}).Reachable x y ∨
      (G.deleteEdges {s(a,b)}).Reachable x a ∨ (G.deleteEdges {s(a,b)}).Reachable x b := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl .rfl
  | @tail u v _ huv ih =>
    rcases ih with hu | hr
    · by_cases he : s(u,v) = s(a,b)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inr (Or.inl hu)
        · exact Or.inr (Or.inr hu)
      · exact Or.inl (hu.trans (SimpleGraph.deleteEdges_adj.mpr ⟨huv, he⟩).reachable)
    · exact Or.inr hr

theorem across_subset (e : LatticeBond) (x y : Site) :
    Across e x y ⊆ ⋃ n, Via e x y n := by
  rintro ω ⟨_, h, hn⟩
  have hx : (broken e ω).Reachable x e.1 ∨ (broken e ω).Reachable x (target e) :=
    (reach_end (a := e.1) (b := target e) h).resolve_left hn
  have hy : (broken e ω).Reachable y e.1 ∨ (broken e ω).Reachable y (target e) :=
    (reach_end (a := e.1) (b := target e) h.symm).resolve_left (fun p => hn p.symm)
  rcases hx with ha | hb
  · have hc := hy.resolve_left fun p => hn (ha.trans p.symm)
    obtain ⟨n, hu, hv⟩ := ((eventually_see ha).and (eventually_see hc)).exists
    exact Set.mem_iUnion.mpr ⟨n, Or.inl ⟨hu,hv⟩⟩
  · have hc := hy.resolve_right fun p => hn (hb.trans p.symm)
    obtain ⟨n, hu, hv⟩ := ((eventually_see hb).and (eventually_see hc)).exists
    exact Set.mem_iUnion.mpr ⟨n, Or.inr ⟨hu,hv⟩⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
