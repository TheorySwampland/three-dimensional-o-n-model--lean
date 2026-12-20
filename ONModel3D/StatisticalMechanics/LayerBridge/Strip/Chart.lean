module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Slab
public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Quotient

/-! An injective chart of several separated parallel layers in a finite
quotient, os/vector/bridge.md, lines 21–24, 40–44 and 52–59. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram LayerChain Prism
variable {T K : Type} [AddCommGroup T] [DecidableEq T] [Fintype K]
    {p : Site →+ T} {k : Fin 3} {L w u v : ℕ} {t : K → ℤ}

def region (p : Site →+ T) (k : Fin 3) (L : ℕ) (a : ℤ) (u : ℕ) : Finset T :=
  (slab k L a u).image p

def layers (p : Site →+ T) (k : Fin 3) (L : ℕ) (t : K → ℤ) (u : ℕ) : Finset T :=
  Finset.univ.biUnion (fun b => region p k L (t b) u)

def interface (p : Site →+ T) (k : Fin 3) (L : ℕ) (t : K → ℤ) (w : ℕ) : Finset T :=
  layers p k L t (w+1) \ layers p k L t w

structure Chart (p : Site →+ T) (k : Fin 3) (L w : ℕ) (t : K → ℤ) : Prop where
  pos : 0 < w
  wide : 8*w ≤ L
  inj : ∀ b, Set.InjOn p (slab k L (t b) (8*w) : Set Site)
  disjoint : Pairwise fun b c => Disjoint (region p k L (t b) (8*w)) (region p k L (t c) (8*w))

theorem region_mono (p : Site →+ T) (k : Fin 3) (L : ℕ) (a : ℤ) (h : u ≤ v) :
    region p k L a u ⊆ region p k L a v :=
  Finset.image_mono p (slab_mono k L a h)

theorem mem_layers {x : T} :
    x ∈ layers p k L t u ↔ ∃ b, x ∈ region p k L (t b) u := by
  simp [layers]

theorem region_subset (p : Site →+ T) (k : Fin 3) (L : ℕ) (t : K → ℤ) (u : ℕ) (b : K) :
    region p k L (t b) u ⊆ layers p k L t u :=
  fun _ hx => mem_layers.mpr ⟨b,hx⟩

theorem layers_mono (p : Site →+ T) (k : Fin 3) (L : ℕ) (t : K → ℤ) (h : u ≤ v) :
    layers p k L t u ⊆ layers p k L t v := by
  intro x hx
  obtain ⟨b,hb⟩ := mem_layers.mp hx
  exact mem_layers.mpr ⟨b,region_mono _ _ _ _ h hb⟩

theorem layers_union_interface (p : Site →+ T) (k : Fin 3) (L : ℕ) (t : K → ℤ) (w : ℕ) :
    layers p k L t w ∪ interface p k L t w = layers p k L t (w+1) := by
  rw [interface,Finset.union_comm,Finset.sdiff_union_of_subset (layers_mono _ _ _ _ (Nat.le_succ _))]

namespace Chart

variable (H : Chart p k L w t)
include H

omit [Fintype K] in
theorem injective (b : K) (hu : u+1 ≤ 8*w) :
    Set.InjOn p (neighborhood (slab k L (t b) u) : Set Site) :=
  (H.inj b).mono ((neighborhood_slab _ _ _ _).trans (slab_mono _ _ _ hu))

omit [Fintype K] in
theorem apart (hu : u ≤ 8*w) (hv : v ≤ 8*w) {b c : K} (h : b ≠ c) :
    Disjoint (region p k L (t b) u) (region p k L (t c) v) :=
  (H.disjoint h).mono (region_mono _ _ _ _ hu) (region_mono _ _ _ _ hv)

omit [Fintype K] in
theorem unique (hu : u ≤ 8*w) (hv : v ≤ 8*w) {x : T} {b c : K}
    (hb : x ∈ region p k L (t b) u) (hc : x ∈ region p k L (t c) v) : b = c := by
  by_contra h
  exact Finset.disjoint_left.mp (H.apart hu hv h) hb hc

omit [Fintype K] in
theorem independent (hu : u ≤ 8*w) :
    Pairwise fun b c => Disjoint (region p k L (t b) u) (region p k L (t c) u) :=
  fun _ _ h => H.apart hu hu h

theorem interface_inter (b : K) :
    interface p k L t w ∩ region p k L (t b) (w+1) = (shell k L (t b) w).image p := by
  have hw := H.pos
  ext x
  constructor
  · intro hx
    obtain ⟨ht,hb⟩ := Finset.mem_inter.mp hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    refine Finset.mem_image.mpr ⟨y,Finset.mem_sdiff.mpr ⟨hy,fun h => ?_⟩,rfl⟩
    exact (Finset.mem_sdiff.mp ht).2 (mem_layers.mpr ⟨b,Finset.mem_image_of_mem p h⟩)
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hy, hn⟩ := Finset.mem_sdiff.mp hy
    have hb : p y ∈ region p k L (t b) (w+1) := Finset.mem_image_of_mem p hy
    refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_layers.mpr ⟨b,hb⟩,?_⟩,hb⟩
    intro hz
    obtain ⟨c,hc⟩ := mem_layers.mp hz
    have e := H.unique (by omega) (by omega) hb hc
    subst c
    obtain ⟨z,hz,hp⟩ := Finset.mem_image.mp hc
    have hyz := H.inj b (slab_mono _ _ _ (by omega : w ≤ 8*w) hz)
      (slab_mono _ _ _ (by omega : w+1 ≤ 8*w) hy) hp
    exact hn (hyz ▸ hz)

end Chart

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
