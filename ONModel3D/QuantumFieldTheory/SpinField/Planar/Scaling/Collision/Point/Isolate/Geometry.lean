module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Close

/-! Strict separation persists for a common neighborhood of all the
labels. Reflecting a list switches sides while preserving distinctness
within the list. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter QFTInfra.Foundation
open Collision.Ring (Wall)
open scoped Topology

variable {w : Wall} {x : Point 2} {P Q U V : List (Point 2)} {δ : ℝ} {k : ℕ}

theorem ne_mirror_of_neg (hx : w.gap x < 0) : x ≠ w.mirror x := by
  intro he
  have hm := w.mirror_gap x
  rw [← he] at hm
  exact hx.asymm (hm.trans_gt (neg_pos.mpr hx))

theorem Interior.disjoint (hp : Interior w P) (hu : Exterior w U V) :
    P.Disjoint (U ++ V) :=
  fun {_} hi hj => (hp _ hi).asymm (hu _ hj)

theorem Interior.append_nodup (hp : Interior w P) (hu : Exterior w U V)
    (hn : P.Nodup) (he : (U ++ V).Nodup) : ((P ++ U) ++ V).Nodup := by
  rw [List.append_assoc]
  refine List.nodup_append.mpr ⟨hn, he, ?_⟩
  rintro p hi _ hj rfl
  exact hp.disjoint hu hi hj

theorem Interior.mirror_nodup (hp : Interior w P) (hq : Interior w Q)
    (hn : P.Nodup) (hm : Q.Nodup) : (Q ++ P.map w.mirror).Nodup := by
  refine List.nodup_append.mpr ⟨hm, hn.map w.mirror_injective, ?_⟩
  rintro q hi _ hj rfl
  obtain ⟨p, h, rfl⟩ := List.mem_map.mp hj
  exact (hq _ hi).asymm ((w.mirror_gap p).trans_gt (neg_pos.mpr (hp _ h)))

private theorem reflected_interior (hu : Exterior w U V) :
    Interior w ((V ++ U).map w.mirror) := by
  intro y hy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  rw [w.mirror_gap]
  exact neg_neg_of_pos (hu _ (List.perm_append_comm.mem_iff.mp hp))

theorem Exterior.mirror_disjoint (hu : Exterior w U V) (hd : U.Disjoint V) :
    (V.map w.mirror ++ U).Disjoint (U.map w.mirror ++ V) := by
  have he := (reflected_interior hu).disjoint hu
  rw [List.map_append, List.disjoint_append_left, List.disjoint_append_right,
    List.disjoint_append_right] at he
  rw [List.disjoint_append_left, List.disjoint_append_right, List.disjoint_append_right]
  exact ⟨⟨hd.symm.map w.mirror_injective, he.1.2⟩, he.2.1.symm, hd⟩

theorem Exterior.mirror_nodup (hu : Exterior w U V) (he : (U ++ V).Nodup) :
    ((V.map w.mirror ++ U) ++ (U.map w.mirror ++ V)).Nodup := by
  have hm := (List.perm_append_comm.nodup_iff.mp he).map w.mirror_injective
  have hn := (reflected_interior hu).append_nodup hu hm he
  simp only [List.map_append, List.append_assoc] at hn ⊢
  exact ((List.perm_append_comm_assoc _ _ _).append_left _).nodup_iff.mp hn

private theorem interior_of_dist (h : ∀ p ∈ P, dist p x < δ) (hle : δ ≤ -w.gap x) :
    Interior w P := by
  intro p hp
  linarith only [w.gap_sub_le_dist p x, h p hp, hle]

theorem Close.interior (h : Close δ P (List.replicate k x)) (hle : δ ≤ -w.gap x) :
    Interior w P :=
  interior_of_dist (close_replicate_iff.mp h).2 hle

theorem Isolated.neighborhood (hi : Isolated w x U V) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ P, (∀ p ∈ P, dist p x < δ) → Interior w P) ∧
      ∀ A B, Close δ A U → Close δ B V → Exterior w A B := by
  have hs : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ y ∈ U ++ V, δ < w.gap y :=
    (eventually_all_finite (U ++ V).finite_toSet).mpr fun y hy => gt_mem_nhds (hi.2 y hy)
  have ht : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < -w.gap x := gt_mem_nhds (neg_pos.mpr hi.1)
  obtain ⟨δ, hδ, h₁, h₂⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and
    ((ht.and hs).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ, hδ, fun _ h => interior_of_dist h h₁.le, ?_⟩
  intro A B hA hB p hp
  obtain ⟨y, hy, hpy⟩ := (hA.append hB).mem hp
  rw [dist_comm] at hpy
  linarith only [w.gap_sub_le_dist y p, hpy, h₂ y hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
