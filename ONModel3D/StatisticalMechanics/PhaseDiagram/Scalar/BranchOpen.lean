module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BranchInfinite
import Mathlib.Tactic.FinCases

/-! Joining the infinite components which meet a finite region,
continuity/scalar-phase §4.3. No connection between their original
representatives is assumed. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Branch

variable {G H : SimpleGraph Site} {D : Set Site}

private theorem away_graph (he : ∀ x y, x ∉ D → y ∉ D → (G.Adj x y ↔ H.Adj x y)) :
    G.induce Dᶜ = H.induce Dᶜ := by
  ext x y
  exact he x.val y.val x.property y.property

private theorem reach_inside (hc : (G.induce D).Connected) {x y : Site}
    (hx : x ∈ D) (hy : y ∈ D) : G.Reachable x y :=
  (hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩).map (SimpleGraph.Embedding.induce D).toHom

theorem three_of_open (hstep : ∀ ⦃x y⦄, H.Adj x y → dist x y ≤ 1)
    (hd : D.Finite) (hle : H ≤ G) (hc : (G.induce D).Connected)
    (he : ∀ x y, x ∉ D → y ∉ D → (G.Adj x y ↔ H.Adj x y))
    (b : Fin 3 → Site) (hb : ∀ k, b k ∈ D ∧ InfiniteAt H (b k))
    (hs : ∀ k l, k ≠ l → ¬ H.Reachable (b k) (b l)) : Three G D := by
  choose z hr hi using fun k => (hb k).2.exists_away hstep hd (hb k).1
  refine ⟨hc, b 0, (hb 0).1, z, fun k => ⟨?_, ?_⟩, ?_⟩
  · exact (reach_inside hc (hb 0).1 (hb k).1).trans ((hr k).mono hle)
  · simp only [Avoid, away_graph he]
    exact hi k
  · intro k l hkl h
    rw [away_graph he] at h
    exact hs k l hkl (((hr k).trans (h.map
      (SimpleGraph.Embedding.induce Dᶜ).toHom)).trans (hr l).symm)

/-- If an infinite component after opening misses the modified region,
it already was an infinite component before opening. -/
theorem unique_of_open (hle : H ≤ G) (hc : (G.induce D).Connected)
    (he : ∀ x y, x ∉ D → y ∉ D → (G.Adj x y ↔ H.Adj x y))
    (hall : ∀ x, InfiniteAt H x → ∃ y ∈ D, H.Reachable x y) :
    ∀ x y, InfiniteAt G x → InfiniteAt G y → G.Reachable x y := by
  have meets (x : Site) (hx : InfiniteAt G x) : ∃ u ∈ D, G.Reachable x u := by
    by_contra hn
    have hxd : x ∉ D := fun h => hn ⟨x, h, .rfl⟩
    have hi : InfiniteAt H x := by
      refine Set.Infinite.mono (fun y hy => ?_) hx
      have ha : Avoid G D x y := by
        by_contra h
        obtain ⟨v, hv, hv'⟩ := first_hit hy hxd h
        exact hn ⟨v, hv, (hv' ∅ (Set.empty_subset _) (Set.notMem_empty _)).reachable⟩
      rw [Avoid, away_graph he] at ha
      exact Avoid.reachable ha
    obtain ⟨v, hv, hv'⟩ := hall x hi
    exact hn ⟨v, hv, hv'.mono hle⟩
  intro x y hx hy
  obtain ⟨u, hu, hu'⟩ := meets x hx
  obtain ⟨v, hv, hv'⟩ := meets y hy
  exact (hu'.trans (reach_inside hc hu hv)).trans hv'.symm

theorem unique_of_open_two (hle : H ≤ G) (hc : (G.induce D).Connected)
    (he : ∀ x y, x ∉ D → y ∉ D → (G.Adj x y ↔ H.Adj x y))
    (hn : ¬ ∃ b : Fin 3 → Site, (∀ k, InfiniteAt H (b k)) ∧
      ∀ k l, k ≠ l → ¬ H.Reachable (b k) (b l))
    {x y : Site} (hx : x ∈ D) (hy : y ∈ D)
    (hix : InfiniteAt H x) (hiy : InfiniteAt H y) (hxy : ¬ H.Reachable x y) :
    ∀ u v, InfiniteAt G u → InfiniteAt G v → G.Reachable u v := by
  refine unique_of_open hle hc he fun z hz => ?_
  by_cases hzx : H.Reachable z x
  · exact ⟨x, hx, hzx⟩
  by_cases hzy : H.Reachable z y
  · exact ⟨y, hy, hzy⟩
  let b (k : Fin 3) := if k = 0 then x else if k = 1 then y else z
  exfalso
  apply hn
  refine ⟨b, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp [b, hix, hiy, hz]
  · have hyx : ¬ H.Reachable y x := fun h => hxy h.symm
    have hxz : ¬ H.Reachable x z := fun h => hzx h.symm
    have hyz : ¬ H.Reachable y z := fun h => hzy h.symm
    intro k l hkl
    fin_cases k <;> fin_cases l <;>
      first | exact (hkl rfl).elim | exact hxy | exact hyx | exact hxz | exact hzx |
        exact hyz | exact hzy

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
