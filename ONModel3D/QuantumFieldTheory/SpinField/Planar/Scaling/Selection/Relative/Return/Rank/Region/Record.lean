module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Limit

/-! The finite record outside the inner cube includes the lower test,
the outer wall, and the recorded part of the coordinate plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open Finset StatisticalMechanics
open scoped Classical

def planeBox (m : ℕ) : Finset Site := (box m).filter fun x => x 0 = 0

def exteriorRecord (o : Site) (t h m : ℕ) (Y : Finset Site) : Finset Site :=
  (Y ∪ Return.record o h (box m) ∪ wall o (24*t)) \ core o t

structure RecordRegion (o : Site) (t h m : ℕ) (Y : Finset Site) : Prop where
  core_disjoint : Disjoint (core o t) (exteriorRecord o t h m Y)
  plane_inside : planeRecord o t ⊆ exteriorRecord o t h m Y
  plane_recorded : planeRecord o t ⊆ Return.record o h (box m)
  outer_inside : wall o (24*t) ⊆ exteriorRecord o t h m Y
  lower_inside : Y ⊆ exteriorRecord o t h m Y
  plane_covered : planeBox m ⊆ core o t ∪ exteriorRecord o t h m Y
  record_on_plane : Return.record o h (box m) ⊆ planeBox m
  outside_plane_recorded : exteriorRecord o t h m Y ∩ planeBox m ⊆ Return.record o h (box m)
  hidden_disjoint : Disjoint (hidden o t) (exteriorRecord o t h m Y)

theorem record_region {o : Site} {t h s m : ℕ} (ht : 1 ≤ t) (hs : 24*t ≤ s)
    (hm : move o (box s) ⊆ box m) (hh : h ≤ t) (ho : o 0 = 0)
    (Y : Finset Site) (hY : ∀ y ∈ Y, y 0 ≤ -400*(s:ℤ)) : RecordRegion o t h m Y := by
  have hphys := physical_region o ht
  have hsz : zone o t ⊆ move o (box s) := by
    intro x hx
    exact Stiffness.Walk.mem_ball.mpr ((Stiffness.Walk.mem_ball.mp (zone_subset_box hx)).trans
      (Nat.cast_le.mpr hs))
  have hcs : core o t ⊆ move o (box s) := by
    intro x hx
    exact Stiffness.Walk.mem_ball.mpr ((mem_core.mp hx).trans
      (by exact_mod_cast (show 8*t ≤ s by omega)))
  have hhc : move o (box h) ⊆ core o t := by
    intro x hx
    exact mem_core.mpr ((Stiffness.Walk.mem_ball.mp hx).trans
      (by exact_mod_cast (show h ≤ 8*t by omega)))
  have hy₁ (x) (hx : x ∈ Y) : x ∉ move o (box s) := by
    intro hc
    have hz := hY x hx
    have hx₀ := (Recovery.Block.Cover.mem_cube.mp hc 0).1
    rw [ho] at hx₀
    omega
  have hbase (x) (hx : x ∈ planeBox m) (hc : x ∉ core o t) :
      x ∈ Return.record o h (box m) := by
    obtain ⟨hm,hzero⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hm,hzero,fun he => hc (hhc he)⟩
  have hplane (x) (hx : x ∈ planeRecord o t) : x ∉ core o t :=
    fun hc => disjoint_left.mp hphys.core_disjoint hc (mem_union_left _ (hphys.plane_inside hx))
  have hj : planeRecord o t ⊆ Return.record o h (box m) := by
    intro x hx
    have hxm := hm (hsz (planeRecord_subset o t hx))
    exact hbase x (mem_filter.mpr ⟨hxm,(mem_planeRecord.mp hx).2⟩) (hplane x hx)
  refine ⟨disjoint_left.mpr (fun x hc hv => (mem_sdiff.mp hv).2 hc),?_,hj,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact mem_sdiff.mpr ⟨mem_union_left _ (mem_union_right _ (hj hx)),hplane x hx⟩
  · intro x hx
    exact mem_sdiff.mpr ⟨mem_union_right _ hx,
      fun hc => disjoint_left.mp hphys.core_disjoint hc (mem_union_right _ hx)⟩
  · intro x hx
    exact mem_sdiff.mpr ⟨mem_union_left _ (mem_union_left _ hx),fun hc => hy₁ x hx (hcs hc)⟩
  · intro x hx
    by_cases hc : x ∈ core o t
    · exact mem_union_left _ hc
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _
      (mem_union_right _ (hbase x hx hc)),hc⟩)
  · intro x hx
    obtain ⟨hm,hzero,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hm,hzero⟩
  · intro x hx
    exact hbase x (mem_inter.mp hx).2 (mem_sdiff.mp (mem_inter.mp hx).1).2
  · apply disjoint_left.mpr
    intro x hx hv
    have hr := hidden_subset_ring hx
    rcases mem_union.mp (mem_sdiff.mp hv).1 with h | hw
    · rcases mem_union.mp h with hy|hz
      · exact hy₁ x hy (hsz (ring_subset_zone hr))
      · exact (mem_sdiff.mp hx).2 (mem_planeRecord.mpr ⟨hr,(mem_filter.mp hz).2.1⟩)
    · exact disjoint_left.mp hphys.hidden_disjoint hx (mem_union_left _ (mem_union_right _ hw))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
