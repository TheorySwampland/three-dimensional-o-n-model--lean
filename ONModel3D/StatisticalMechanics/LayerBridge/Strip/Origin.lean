module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Chart

/-! Move the local chart to height zero and retain separation at the
outer interpolation scale, os/vector/bridge.md, lines 40–44 and 52–61. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

variable {T K : Type} [AddCommGroup T] [DecidableEq T]
    {p : Site →+ T} {k : Fin 3} {L w u : ℕ} {t : K → ℤ}

theorem shell_subset_region (p : Site →+ T) (k : Fin 3) (L : ℕ) (a : ℤ) (u : ℕ) :
    (shell k L a u).image p ⊆ region p k L a (u+1) :=
  Finset.image_mono p Finset.sdiff_subset

namespace Chart

theorem origin_injective_of_le (H : Chart p k L w t) [Nonempty K] (hu : u+1 ≤ 8*w) :
    Set.InjOn p (neighborhood (slab k L 0 u) : Set Site) := by
  obtain ⟨b⟩ := ‹Nonempty K›
  have hm (x : Site) (hx : x ∈ neighborhood (slab k L 0 u)) :
      Pi.single k (t b) + x ∈ slab k L (t b) (8*w) := by
    rw [slab_move, mem_move]
    exact slab_mono k L 0 hu (neighborhood_slab _ _ _ _ hx)
  intro x hx y hy hxy
  exact add_left_cancel (H.inj b (hm x hx) (hm y hy) (by rw [map_add, map_add, hxy]))

theorem origin_injective (H : Chart p k L w t) [Nonempty K] :
    Set.InjOn p (neighborhood (slab k L 0 (w+1)) : Set Site) := by
  have hw := H.pos
  exact H.origin_injective_of_le (by omega)

theorem separate (H : Chart p k L w t) (b : K) {c : K} (hne : b ≠ c) :
    Disjoint (region p k L (t b) (3*w+1)) (region p k L (t c) (w+1)) := by
  have hw := H.pos
  exact H.apart (by omega) (by omega) hne

end Chart

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
