module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen.Definition

/-! Reveal the covering cubes with the same plane record throughout.
The true separating wall still closes the last conditional term. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen

open Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian Scaling.Equator.Window
open Ramp (Panel truth truth_union truth_disjoint)
open Recovery.Block.Screen (region clip cost region_mono neighborhood_cover)

variable {ν : Ramp.Channel.State} {T Z A B D : Finset Site}
    {r : ℕ} {ε X : ℝ} {Y : Panel}

theorem chain (hν : IsFreeBoundaryState betaChi ν)
    (hb : Disjoint (region T (2*r)) B)
    (hc : ∀ c ∈ T, ∀ U ⊆ T, cost ν X c r
      ((Z ∪ region U r) ∩ move c (box (2*r))) (clip Y (move c (box (2*r)))) ≤ ε) :
    cmi (Ramp.White.table hν X).H (truth B) (truth Z ∪ Y.read) (truth (region T r)) ≤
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
    have hi := (Recovery.Block.Screen.one hν hb.2 Y (Z ∪ region T r) X).trans
      (hc c (mem_insert_self ..) T (subset_insert ..))
    rw [truth_union,show Y.read ∪ (truth Z ∪ truth (region T r)) =
      (truth Z ∪ Y.read) ∪ truth (region T r) by ac_rfl] at hi
    rw [he,truth_union,cmi_chain,card_insert_of_notMem hct,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    exact add_le_add h hi

theorem close (hν : IsFreeBoundaryState betaChi ν)
    (h : Recovery.Block.Screen.Separates T r A B D)
    (hc : cmi (Ramp.White.table hν X).H (truth B) (truth Z ∪ Y.read)
      (truth (region T r)) ≤ ε) :
    cmi (Ramp.White.table hν X).H (truth B) (truth Z ∪ Y.read) (truth A) ≤ ε := by
  let t := Ramp.White.table hν X
  let E := truth Z ∪ Y.read
  change cmi t.H (truth B) E (truth (region T r)) ≤ ε at hc
  have hs : neighborhood D ⊆ region T r ∪ D :=
    (neighborhood_cover D).trans (union_subset_union h.1 (Subset.refl _))
  have h' := Ramp.reveal t.ssa
    (truth_disjoint (h.2.1.symm.mono_right (region_mono (by omega : r ≤ 2*r)))) (truth A) E
  refine h'.trans ((add_le_of_nonpos_right ?_).trans hc)
  rw [union_comm E]
  rcases h.2.2 with ⟨hi,hj⟩|⟨hi,hj⟩
  · rw [cmi_symm]
    exact Recovery.Block.Screen.frozen t hν hi hj hs E
  exact Recovery.Block.Screen.frozen t hν hi hj hs E

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen
end
