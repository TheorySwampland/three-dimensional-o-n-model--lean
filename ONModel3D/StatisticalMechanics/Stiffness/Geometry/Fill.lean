module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Lattice
import Mathlib.Data.Set.Finite.Basic

/-! A set of sites together with the finite components of its complement.
A filled joined set is joined, its inner boundary lies in the original set,
and two filled joined sets are nested or disjoint, continuity/road.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {K L : Set Site} {x y z : Site} {i : Fin 3}

/-- The sites which no infinite path avoiding the set reaches. -/
def fill (K : Set Site) : Set Site := {x | (cluster Kᶜ x).Finite}

theorem subset_fill (K : Set Site) : K ⊆ fill K := fun x hx => by
  change (cluster Kᶜ x).Finite
  have hn : x ∉ Kᶜ := Set.notMem_compl_iff.mpr hx
  rw [cluster_outside hn]
  exact Set.finite_singleton x

theorem fill_cluster (hx : x ∈ fill K) (hy : y ∈ cluster Kᶜ x) : y ∈ fill K := by
  change (cluster Kᶜ y).Finite
  rwa [cluster_eq hy]

/-- A site of the filled set next to its exterior belongs to the original set. -/
theorem fill_boundary (hx : x ∈ fill K) (hy : y ∉ fill K) (h : (linked Set.univ).Adj x y) :
    x ∈ K := by
  by_contra hn
  have hk : y ∉ K := fun h => hy (subset_fill K h)
  exact hy (fill_cluster hx (linked_adj.mpr
    ⟨hn, hk, (linked_adj.mp h).2.2⟩ : (linked Kᶜ).Adj x y).reachable)

theorem fill_subset (h : K ⊆ fill L) : fill K ⊆ fill L := by
  intro z hz
  by_contra hn
  have hs : cluster Lᶜ z ⊆ Kᶜ := fun y hy hk => hn (by
    have : (cluster Lᶜ y).Finite := h hk
    rwa [cluster_eq hy] at this)
  have hz' : z ∈ cluster Lᶜ z := mem_cluster_self _ _
  exact hn (Set.Finite.subset hz ((cluster_joined Lᶜ z).subset_cluster hz' hs))

theorem fill_mono (h : K ⊆ L) : fill K ⊆ fill L := fill_subset (h.trans (subset_fill L))

theorem site_infinite : (Set.univ : Set Site).Infinite := Set.infinite_univ

theorem fill_empty : fill ∅ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => site_infinite (hx.subset ?_)
  rw [Set.compl_empty]
  exact joined_univ.subset_cluster (Set.mem_univ x) subset_rfl

/-- Every finite component of the complement touches the set. -/
theorem fill_reach (hK : K.Nonempty) (hx : x ∈ fill K) :
    ∃ k ∈ K, (linked (fill K)).Reachable x k := by
  by_cases hxK : x ∈ K
  · exact ⟨x, hxK, .rfl⟩
  obtain ⟨k, hk⟩ := hK
  by_contra hn
  have hs : cluster Kᶜ x ⊆ fill K := fun y hy => fill_cluster hx hy
  have h : k ∈ cluster Kᶜ x := by
    refine reachable_inside (joined_univ x (Set.mem_univ x) k (Set.mem_univ k))
      (mem_cluster_self _ _) fun u hu v hv => ?_
    by_contra hc
    have hvK : v ∈ K := by
      by_contra hv'
      exact hc (SimpleGraph.Reachable.trans hu (linked_adj.mpr
        ⟨cluster_subset hxK hu, hv', (linked_adj.mp hv).2.2⟩).reachable)
    refine hn ⟨v, hvK, ?_⟩
    have h₁ : (linked (fill K)).Reachable x u :=
      (cluster_joined Kᶜ x x (mem_cluster_self _ _) u hu).mono (linked_mono hs)
    exact h₁.trans (linked_adj.mpr ⟨hs hu, subset_fill K hvK, (linked_adj.mp hv).2.2⟩).reachable
  exact cluster_subset hxK h hk

theorem fill_joined (hK : Joined K) : Joined (fill K) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · rw [fill_empty]
    exact fun _ h => h.elim
  intro x hx y hy
  obtain ⟨a, ha, hxa⟩ := fill_reach hne hx
  obtain ⟨b, hb, hyb⟩ := fill_reach hne hy
  exact hxa.trans (((hK a ha b hb).mono (linked_mono (subset_fill K))).trans hyb.symm)

/-- Filled joined sets which do not meet are nested or disjoint. -/
theorem fill_nested (hK : Joined K) (hL : Joined L) (h : Disjoint K L) :
    fill K ⊆ fill L ∨ fill L ⊆ fill K ∨ Disjoint (fill K) (fill L) := by
  have inside {K L : Set Site} (hL : Joined L) (h : Disjoint K L)
      (hn : ¬ Disjoint L (fill K)) : fill L ⊆ fill K := by
    obtain ⟨l, hl, hk⟩ := Set.not_disjoint_iff.mp hn
    exact fill_subset fun y hy => fill_cluster hk
      (hL.subset_cluster hl (Set.subset_compl_iff_disjoint_left.mpr h) hy)
  by_cases h₁ : Disjoint L (fill K)
  · by_cases h₂ : Disjoint K (fill L)
    · refine .inr (.inr (Set.disjoint_left.mpr fun z hz hz' => ?_))
      obtain ⟨k, hk, hr⟩ := fill_reach (by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty.mp hne, fill_empty] at hz
        exact hz) hz
      exact Set.disjoint_left.mp h₂ hk (fill_cluster hz' ((fill_joined hK).subset_cluster hz
        (Set.subset_compl_iff_disjoint_left.mpr h₁) (subset_fill K hk)))
    · exact .inl (inside hK h.symm h₂)
  · exact .inr (.inl (inside hL h h₁))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
