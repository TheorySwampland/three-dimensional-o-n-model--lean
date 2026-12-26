module

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Zorn
import Mathlib.Order.Filter.AtTopBot.Basic

/-! A minimal nonempty closed invariant set works for both directions
of a homeomorphism. Shifting the orbit by one step leaves its tail
filter unchanged, so its cluster points form an invariant set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return

open Filter Set

variable {X : Type*} [TopologicalSpace X]

private theorem reverse_image (T : X ≃ₜ X) {K : Set X} (he : T '' K = K) :
    T.symm '' K = K := by
  rw [T.image_symm, ← he, T.preimage_image, he]

private theorem cluster_image (T : X ≃ₜ X) (L : Filter X) (he : map T L = L) :
    T '' {y | ClusterPt y L} = {y | ClusterPt y L} := by
  rw [T.image_eq_preimage_symm]
  ext y
  have h := T.isInducing.mapClusterPt_iff (l := L) (x := T.symm y)
  rw [MapClusterPt, he, T.apply_symm_apply] at h
  exact h.symm

variable [CompactSpace X]

private theorem recurrent (T : X ≃ₜ X) {K : Set X} (hc : IsClosed K) (he : T '' K = K)
    (hm : ∀ D : Set X, D.Nonempty → IsClosed D → T '' D = D → D ⊆ K → K ⊆ D)
    {x : X} (hx : x ∈ K) : MapClusterPt x atTop (fun n : ℕ => T^[n] x) := by
  let u (n : ℕ) := T^[n] x
  let L := map u atTop
  have hs : map T L = L := by
    have h : T ∘ u = u ∘ (fun n : ℕ => n+1) :=
      funext fun n => (Function.iterate_succ_apply' T n x).symm
    unfold L
    rw [map_map, h, ← map_map, map_add_atTop_eq_nat]
  have ht : MapsTo T K K := mapsTo_iff_image_subset.mpr he.subset
  have hL : L ≤ 𝓟 K :=
    le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall fun n => ht.iterate n hx))
  obtain ⟨y,_,hy⟩ := hc.isCompact.exists_clusterPt hL
  exact hm _ ⟨y,hy⟩ isClosed_setOfPred_clusterPt (cluster_image T L hs)
    (fun z hz => isClosed_iff_clusterPt.mp hc z (ClusterPt.mono hz hL)) hx

theorem minimal [T2Space X] [Nonempty X] (T : X ≃ₜ X) :
    ∃ K : Set X, K.Nonempty ∧ IsClosed K ∧ T '' K = K ∧ ∀ x ∈ K,
      MapClusterPt x atTop (fun n : ℕ => T^[n] x) ∧
      MapClusterPt x atTop (fun n : ℕ => T.symm^[n] x) := by
  let S := {K : Set X | K.Nonempty ∧ IsClosed K ∧ T '' K = K}
  have hm : ∃ K, Minimal (· ∈ S) K := by
    refine zorn_superset S fun c hs hd => ?_
    refine ⟨⋂₀ c, ⟨?_, isClosed_sInter fun _ h => (hs h).2.1, ?_⟩,
      fun _ h => sInter_subset_of_mem h⟩
    · rcases c.eq_empty_or_nonempty with rfl | hn
      · rw [sInter_empty]
        exact univ_nonempty
      have := hn.coe_sort
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (IsChain.directedOn hd.symm) (fun _ h => (hs h).1) (fun _ h => (hs h).2.1.isCompact)
        (fun _ h => (hs h).2.1)
    · rw [T.image_eq_preimage_symm, preimage_sInter, sInter_eq_biInter]
      exact iInter_congr fun D => iInter_congr fun h =>
        (T.image_eq_preimage_symm D).symm.trans (hs h).2.2
  obtain ⟨K,hK⟩ := hm
  obtain ⟨hn,hc,he⟩ := hK.prop
  refine ⟨K,hn,hc,he,fun _ hx => ⟨recurrent T hc he ?_ hx,
    recurrent T.symm hc (reverse_image T he) ?_ hx⟩⟩
  · exact fun _ h₁ h₂ h₃ => hK.2 ⟨h₁,h₂,h₃⟩
  · exact fun _ h₁ h₂ h₃ => hK.2 ⟨h₁,h₂,reverse_image T.symm h₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return
