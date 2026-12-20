module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Chart
public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Energy

/-! Separating collars in a periodic chart and their interpolation cost,
os/vector/bridge.md, lines 40–48. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open Strip LayerChain PhaseDiagram

variable {T : Type} [AddCommGroup T] [DecidableEq T]

def collar (p : Site →+ T) (k : Fin 3) (L : ℕ) (t : ℤ) (u : ℕ) : Finset T :=
  region p k L t (u+1) \ region p k L t u

theorem collar_card (p : Site →+ T) (k : Fin 3) (t : ℤ) {L u : ℕ} (hu : u ≤ L) :
    (collar p k L t u).card ≤ 64 * (face k L).card := by
  have h : collar p k L t u ⊆ (shell k L t u).image p := by
    apply Finset.coe_subset.mp
    simp only [collar, region, shell, Finset.coe_sdiff, Finset.coe_image]
    exact Set.subset_image_sdiff _ _ _
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (shell_le k t hu))

theorem collar_cross (p : Site →+ T) (k : Fin 3) (L : ℕ) (t : ℤ) (u : ℕ) (e : T × Fin 3)
    (hl : e.1 ∉ collar p k L t u) (hr : torusTarget p e ∉ collar p k L t u) :
    e.1 ∈ region p k L t u ↔ torusTarget p e ∈ region p k L t u := by
  have hi := Finset.image_mono p (neighborhood_slab k L t u)
  constructor
  · intro hx
    by_contra hy
    exact hr (Finset.mem_sdiff.mpr
      ⟨hi (torus_edge_inside p (slab k L t u) e (.inl hx)).2, hy⟩)
  · intro hy
    by_contra hx
    exact hl (Finset.mem_sdiff.mpr
      ⟨hi (torus_edge_inside p (slab k L t u) e (.inr hy)).1, hx⟩)

theorem collar_ramp [Fintype T] {K : Type} {p : Site →+ T} {k : Fin 3} {L w : ℕ}
    {t : K → ℤ} (h : Chart p k L w t) (b : K) :
    ∃ r : T → ℝ, (∀ x ∈ collar p k L (t b) (2*w), r x = 1) ∧
      (∀ x ∈ collar p k L (t b) (4*w), r x = 0) ∧
      (∑ e : T × Fin 3, (r e.1 - r (torusTarget p e))^2) ≤
        288 * ((face k L).card : ℝ) / w := by
  have hw := h.pos
  have hL : 2*w+1+w ≤ L := le_trans (by omega) h.wide
  obtain ⟨r, hi, ho, he⟩ := exists_ramp k (t b) hw (by omega) hL (h.injective b (by omega))
  refine ⟨r, fun x hx => hi x (Finset.mem_sdiff.mp hx).1, ?_, he⟩
  intro x hx
  exact ho x fun hm => (Finset.mem_sdiff.mp hx).2
    (region_mono p k L (t b) (by omega : 2*w+1+w ≤ 4*w) hm)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
