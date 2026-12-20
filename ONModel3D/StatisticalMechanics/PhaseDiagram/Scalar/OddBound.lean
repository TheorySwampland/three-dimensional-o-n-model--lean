module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.OddPath

/-! The fixed-source, fixed-second-graph estimate (7) of
continuity/scalar-variance/finite.md, lines 73–88. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

variable {l r k L : ℕ} {x y : Site} {D : Bits l} {p : ℝ} {A : Finset (Finset Site)}

theorem sourced.box_le (hD : sourced D x y) (F : Bits l) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hl : dist x y = (L:ℝ)) (hsize : ∀ C ∈ A, C.card = k) (hsep : ∀ C ∈ A, Separated r C)
    (hpath : ∀ P : Set Site, x ∈ P →
      (∀ p ∈ P, ∀ a : ℕ, 2*a ≤ L → ∃ q ∈ P, dist p q = (a:ℝ)) →
      ∃ C ∈ A, ∀ c ∈ C, ∃ p ∈ P, p ∈ move c (box r))
    (hinside : ∀ C ∈ A, cells r C ⊆ box l) :
    Reveal.prob p {ω | x ∉ ghost D F ω ∧ ω ∉ bad r k A (ghost D F)} ≤
      (1-p^(3*(2*r+1)^3))^((k+1)/2) := by
  by_cases hs : ∀ z, (graph (edges D)).Reachable x z → z ∈ box l
  · let P := {z | (graph (edges D)).Reachable x z}
    have hx : x ∈ P := SimpleGraph.Reachable.rfl
    obtain ⟨C, hc, hvisit⟩ := hpath P hx (component_spread (hD.reachable hs) hl)
    exact Reveal.box_le hp hc (hsize C hc) (hsep C hc) (openGraph D F) (box l : Set Site)ᶜ x
      (openGraph_changes D F) (openGraph_open D F) (Reveal.innerEdges_covered (hinside C hc))
      (P := P) (fun ω z hz => SimpleGraph.Reachable.mono (graph_le_openGraph D F ω)
        (SimpleGraph.Reachable.symm hz)) hvisit
  · push Not at hs
    obtain ⟨z, hr, hz⟩ := hs
    have he : {ω | x ∉ ghost D F ω ∧ ω ∉ bad r k A (ghost D F)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h => h.1 (ghost_of_exterior F ω hz hr)
    rw [he]
    simpa only [Reveal.prob, Set.indicator_empty, Pi.zero_apply, Finset.sum_const_zero] using
      pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (n := 3*(2*r+1)^3) hp.1 hp.2)) ((k+1)/2)

theorem sourced.reveal_le (hD : sourced D x y) (F : Bits l) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hl : dist x y = (L:ℝ))
    (hgood : ∀ C ∈ A, C.card = k ∧ Separated r C ∧ ∀ S ⊆ C, ∀ u ∈ cells r S,
      (∑ v ∈ cells r S, (1 + dist u v)⁻¹) ≤ spreadEnergy * (r:ℝ)^2)
    (hpath : ∀ P : Set Site, x ∈ P →
      (∀ p ∈ P, ∀ a : ℕ, 2*a ≤ L → ∃ q ∈ P, dist p q = (a:ℝ)) →
      ∃ C ∈ A, ∀ c ∈ C, ∃ p ∈ P, p ∈ move c (box r))
    (hinside : ∀ C ∈ A, cells r C ⊆ box l) :
    Reveal.prob p {ω | x ∉ ghost D F ω ∧ ω ∉ bad r k A (ghost D F)} ≤
      (1-p^(3*(2*r+1)^3))^((k+1)/2) :=
  hD.box_le F hp hl (fun C hC => (hgood C hC).1) (fun C hC => (hgood C hC).2.1) hpath hinside

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
