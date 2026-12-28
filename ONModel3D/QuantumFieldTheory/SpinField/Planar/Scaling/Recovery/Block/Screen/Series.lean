module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Screen.Clip

/-! The information in the union is a sum of conditional information
increments with the very same panel throughout. A cube is allowed to
meet any of its predecessors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Screen

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy Filter
open Critical NonGaussian Scaling.Equator.Window
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Ramp (Panel Label Table truth sites truth_union sites_union sites_truth sites_read
  truth_disjoint truth_read)


variable {ν : Ramp.Channel.State} {T B : Finset Site} {r : ℕ} {ε X : ℝ} {Y : Panel}

theorem chain (hν : IsFreeBoundaryState betaChi ν)
    (hb : Disjoint (region T (2*r)) B)
    (hc : ∀ c ∈ T, ∀ U ⊆ T, cost ν X c r
      (region U r ∩ move c (box (2*r))) (clip Y (move c (box (2*r)))) ≤ ε) :
    cmi (Ramp.White.table hν X).H (truth B) Y.read (truth (region T r)) ≤
      T.card * ε := by
  induction T using Finset.induction_on with
  | empty =>
    simp [region,cmi,Ramp.truth]
  | @insert c T hct ih =>
    have he (s : ℕ) : region (insert c T) s = region T s ∪ move c (box s) := by
      rw [region,biUnion_insert,union_comm,region]
    rw [he,disjoint_union_left] at hb
    have h := ih hb.1 fun y hy U hu => hc y (mem_insert_of_mem hy) U
      (hu.trans (subset_insert ..))
    have hi := (one hν hb.2 Y (region T r) X).trans
      (hc c (mem_insert_self ..) T (subset_insert ..))
    rw [he,truth_union,cmi_chain,card_insert_of_notMem hct,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    exact add_le_add h hi

theorem region_mono {s : ℕ} (hr : r ≤ s) : region T r ⊆ region T s := by
  intro i hi
  obtain ⟨c,hc,hy⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨c,hc,map_subset_map.mpr (Cut.box_subset hr) hy⟩

theorem close (hν : IsFreeBoundaryState betaChi ν) {A D : Finset Site}
    (hw : neighborhood D \ D ⊆ region T r) (hb : Disjoint (region T (2*r)) B)
    (ha : (A ⊆ D ∧ Disjoint D B) ∨ (B ⊆ D ∧ Disjoint D A))
    (hc : cmi (Ramp.White.table hν X).H (truth B) Y.read (truth (region T r)) ≤ ε) :
    cmi (Ramp.White.table hν X).H (truth B) Y.read (truth A) ≤ ε := by
  let t := Ramp.White.table hν X
  have hs : neighborhood D ⊆ region T r ∪ D :=
    (neighborhood_cover D).trans (union_subset_union hw (Subset.refl _))
  have h' := Ramp.reveal t.ssa
    (truth_disjoint (hb.symm.mono_right (region_mono (by omega : r ≤ 2*r)))) (truth A) Y.read
  refine h'.trans ((add_le_of_nonpos_right ?_).trans hc)
  rw [union_comm Y.read]
  rcases ha with ⟨hi,hj⟩|⟨hi,hj⟩
  · rw [cmi_symm]
    exact frozen t hν hi hj hs Y.read
  exact frozen t hν hi hj hs Y.read

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Screen
