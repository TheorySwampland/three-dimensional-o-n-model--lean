module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Mark

/-! Finite cut parity forces a single bridge to have two infinite sides.
Two marked bridges then have the same colour, scalar-phase §3.3 and §4.4. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open MeasureTheory

variable {ω : Net} {e f : LatticeBond}

private theorem mark_of_cut {a : Line} (h : EvenLine a)
    (hs : ∀ g, a g ≠ 0 → g ∈ support ω) (he : a e = 1)
    (hc : ¬ ((network ω).deleteEdges {s(e.1,target e)}).Reachable e.1 (target e)) :
    Mark (network ω) e.1 (target e) := by
  let H := (network ω).deleteEdges {s(e.1,target e)}
  have hside (x : Site) (hx : H.Reachable x e.1 ↔ ¬ H.Reachable x (target e)) :
      InfiniteAt H x := by
    intro hfin
    have hm (y : Site) : y ∈ hfin.toFinset ↔ H.Reachable x y := hfin.mem_toFinset
    have hc' : Spans hfin.toFinset e := by
      rw [Spans, hm, hm]
      exact hx
    obtain ⟨g, hg, hne, hpos⟩ := h _ _ hc' he
    have hadj : H.Adj g.1 (target g) :=
      SimpleGraph.deleteEdges_adj.mpr ⟨graph_mem_iff.mpr (hs g hpos),
        fun h' => hne (symEdge_injective h')⟩
    rw [Spans, hm, hm] at hg
    have hn : ¬ H.Reachable x g.1 := fun hr => hg.mp hr (hr.trans hadj.reachable)
    exact hn (hg.mpr fun hr => hn (hr.trans hadj.symm.reachable))
  refine ⟨graph_mem_iff.mpr (hs e (he ▸ one_ne_zero)), hside e.1 ?_, hside (target e) ?_, hc⟩
  · exact ⟨fun _ => hc, fun _ => .rfl⟩
  · exact ⟨fun p => (hc p.symm).elim, fun p => (p .rfl).elim⟩

theorem red_of_cut (h : EvenLine ω.1) (ha : ω.1 e = 1) (hb : ω.2 e = 0)
    (hc : ¬ ((network ω).deleteEdges {s(e.1,target e)}).Reachable e.1 (target e)) :
    ω ∈ Red e :=
  ⟨ha, hb, mark_of_cut h (fun _ h' => Or.inl h') ha hc⟩

theorem blue_of_cut (h : EvenLine ω.2) (ha : ω.1 e = 0) (hb : ω.2 e = 1)
    (hc : ¬ ((network ω).deleteEdges {s(e.1,target e)}).Reachable e.1 (target e)) :
    ω ∈ Blue e :=
  ⟨ha, hb, mark_of_cut h (fun _ h' => Or.inr h') hb hc⟩

theorem not_blue_of_red (h : EvenLine ω.1)
    (hu : ∀ x y, InfiniteAt (network ω) x → InfiniteAt (network ω) y →
      (network ω).Reachable x y)
    (hf : ∀ F : Finset (Sym2 Site), ¬ ∃ u : Fin 3 → Site,
      (∀ k, InfiniteAt ((network ω).deleteEdges (F : Set _)) (u k)) ∧
      ∀ k l, k ≠ l → ¬ ((network ω).deleteEdges (F : Set _)).Reachable (u k) (u l))
    (hr : ω ∈ Red e) : ω ∉ Blue f := by
  intro hb
  have hne : e ≠ f := by
    rintro rfl
    exact one_ne_zero (hr.1.symm.trans hb.1)
  obtain ⟨S, he, _, hcut⟩ :=
    hr.2.2.between hb.2.2 (symEdge_injective.ne hne) hu hf
  obtain ⟨g, hg, hge, hpos⟩ := h S e he hr.1
  have hadj : (network ω).Adj g.1 (target g) := graph_mem_iff.mpr (Or.inl hpos)
  have hu' : s(g.1,target g) = s(e.1,target e) ∨ s(g.1,target g) = s(f.1,target f) := by
    by_cases hgin : g.1 ∈ S
    · exact hcut _ _ hadj hgin (hg.mp hgin)
    · rw [Sym2.eq_swap]
      exact hcut _ _ hadj.symm (by_contra fun hn => hgin (hg.mpr hn)) hgin
  rcases hu' with h' | h'
  · exact hge (symEdge_injective h')
  · have hgf : g = f := symEdge_injective h'
    exact hpos (hgf ▸ hb.1)

theorem blue_null_of_red (μ : Measure Net) [IsProbabilityMeasure μ]
    (he : ∀ A, MeasurableSet A → (∀ z, shiftNet z ⁻¹' A = A) → μ A = 0 ∨ μ A = 1)
    (hn : ∀ᵐ ω ∂μ, (∀ x y, InfiniteAt (network ω) x → InfiniteAt (network ω) y →
      (network ω).Reachable x y) ∧
      (∀ F : Finset (Sym2 Site), ¬ ∃ u : Fin 3 → Site,
        (∀ k, InfiniteAt ((network ω).deleteEdges (F : Set _)) (u k)) ∧
        ∀ k l, k ≠ l → ¬ ((network ω).deleteEdges (F : Set _)).Reachable (u k) (u l)))
    (hv : ∀ᵐ ω ∂μ, EvenLine ω.1 ∧ EvenLine ω.2) (hr : ∃ e, 0 < μ (Red e)) :
    ∀ f, μ (Blue f) = 0 := by
  have hm : MeasurableSet (⋃ e, Red e) := MeasurableSet.iUnion measurableSet_red
  have ht (z : Site) : shiftNet z ⁻¹' (⋃ e, Red e) = ⋃ e, Red e := by
    simp only [Set.preimage_iUnion, red_shift]
    exact (moveEdge z).surjective.iUnion_comp Red
  obtain ⟨e, hpos⟩ := hr
  have hfull : (⋃ e, Red e) ∈ ae μ := by
    refine (mem_ae_iff_prob_eq_one hm).mpr ((he _ hm ht).resolve_left ?_)
    exact (hpos.trans_le (measure_mono (Set.subset_iUnion Red e))).ne'
  intro f
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hfull, hn, hv] with ω hw hω hv'
  obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hw
  exact not_blue_of_red hv'.1 hω.1 hω.2 hg

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
