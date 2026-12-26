module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Geometry

/-! The two extreme locations have separate reflecting planes. A
single neighborhood of the left location keeps every split label
strictly to the left of both planes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter QFTInfra.Foundation
open Collision.Ring (Wall)
open List (replicate)
open scoped Topology

variable {w : Wall} {x y : Point 2} {U V X Y : List (Point 2)}

theorem isolated_left (hx : ∀ u ∈ U ++ V, x 0 < u 0) : ∃ w, Isolated w x U V := by
  have hs : ∀ᶠ t in 𝓝 (x 0), ∀ u ∈ U ++ V, t < u 0 :=
    (eventually_all_finite (U ++ V).finite_toSet).mpr fun u hu => gt_mem_nhds (hx u hu)
  obtain ⟨t, ht, he⟩ := ((show ∀ᶠ t in 𝓝[>] (x 0), x 0 < t from self_mem_nhdsWithin).and
    (hs.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨⟨0, t, true⟩, sub_neg.mpr ht, fun u hu => sub_pos.mpr (he u hu)⟩

theorem isolated_right (hx : ∀ u ∈ U ++ V, u 0 < x 0) : ∃ w, Isolated w x U V := by
  have hs : ∀ᶠ t in 𝓝 (x 0), ∀ u ∈ U ++ V, u 0 < t :=
    (eventually_all_finite (U ++ V).finite_toSet).mpr fun u hu => lt_mem_nhds (hx u hu)
  obtain ⟨t, ht, he⟩ := ((show ∀ᶠ t in 𝓝[<] (x 0), t < x 0 from self_mem_nhdsWithin).and
    (hs.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨⟨0, t, false⟩, sub_neg.mpr ht, fun u hu => sub_pos.mpr (he u hu)⟩

theorem Isolated.replicate_disjoint (hi : Isolated w x U V) (hd : U.Disjoint V) (k : ℕ) :
    (replicate k x ++ U).Disjoint V := by
  refine List.disjoint_append_left.mpr ⟨?_, hd⟩
  intro p hp hv
  rw [List.eq_of_mem_replicate hp] at hv
  exact hi.1.asymm (hi.2 x (List.mem_append_right U hv))

theorem slab_walls (hxy : x 0 < y 0) (hs : ∀ u ∈ X ++ Y, x 0 < u 0 ∧ u 0 < y 0)
    (hn : (X ++ Y).Nodup) (k l : ℕ) :
    ∃ a b : Wall, Isolated a x X (replicate l y ++ Y) ∧
      X.Disjoint (replicate l y ++ Y) ∧ ∃ θ : ℝ, 0 < θ ∧
        ∀ P, P.Nodup → Close θ P (replicate k x) →
          Isolated b y Y (P ++ X) ∧ (Y ++ (P ++ X)).Nodup := by
  have hl : ∀ u ∈ X ++ (replicate l y ++ Y), x 0 < u 0 := by
    intro u hu
    simp only [List.mem_append] at hu
    rcases hu with hu | hu | hu
    · exact (hs u (List.mem_append_left Y hu)).1
    · rwa [List.eq_of_mem_replicate hu]
    exact (hs u (List.mem_append_right X hu)).1
  have hr : ∀ u ∈ Y ++ (x :: X), u 0 < y 0 := by
    intro u hu
    simp only [List.mem_append, List.mem_cons] at hu
    rcases hu with hu | rfl | hu
    · exact (hs u (List.mem_append_right X hu)).2
    · exact hxy
    exact (hs u (List.mem_append_left Y hu)).2
  obtain ⟨a, ha⟩ := isolated_left hl
  obtain ⟨b, hb⟩ := isolated_right hr
  have hb₀ := hb.2 x (List.mem_append_right Y List.mem_cons_self)
  have he : Exterior a X Y := by
    intro p hp
    refine ha.2 _ ?_
    exact List.mem_append.mpr ((List.mem_append.mp hp).imp_right (List.mem_append_right _))
  have hd : X.Disjoint (replicate l y ++ Y) := by
    refine List.disjoint_append_right.mpr ⟨?_, hn.disjoint⟩
    intro p hp hy
    have h := (hs p (List.mem_append_left Y hp)).2
    exact h.ne (congrFun (List.eq_of_mem_replicate hy) 0)
  refine ⟨a, b, ha, hd, min (-a.gap x) (b.gap x), lt_min (neg_pos.mpr ha.1) hb₀, ?_⟩
  intro P hp hc
  have hi := hc.interior (min_le_left _ _)
  refine ⟨⟨hb.1, ?_⟩, List.perm_append_comm.nodup_iff.mp (hi.append_nodup he hp hn)⟩
  intro p h
  simp only [List.mem_append] at h
  rcases h with h | h | h
  · exact hb.2 _ (List.mem_append_left _ h)
  · have hh := (close_replicate_iff.mp hc).2 _ h
    rw [dist_comm] at hh
    linarith only [b.gap_sub_le_dist x p, hh.trans_le (min_le_right _ _)]
  exact hb.2 _ (List.mem_append_right _ (List.mem_cons_of_mem _ h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
