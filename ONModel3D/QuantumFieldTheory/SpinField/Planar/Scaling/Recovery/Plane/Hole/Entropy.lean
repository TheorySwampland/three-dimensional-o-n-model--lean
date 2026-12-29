module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Entropy.Submodular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The entropy price of resampling several disjoint holes at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Entropy

open Finset MeasureTheory UniqueCFT.Entropy Scaling.Equator.Loop.Time.Light.Wave
open Scaling.Equator.Prior.Square (shannon)
open scoped BigOperators Classical
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

private theorem sum_removed_le {H : Finset α → ℝ} (h : Submodular H)
    (D : Finset α) (S : Finset ι) (Y : ι → Finset α)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Y i) (Y j)) :
    (∑ i ∈ S, (H D - H (D \ Y i))) ≤ H D - H (D \ S.biUnion Y) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hs := ih fun j hj k hk hne => hd j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hne
    have hdisj : Disjoint (Y i) (S.biUnion Y) := by
      refine disjoint_left.mpr fun x hxi hx => ?_
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
      apply disjoint_left.mp (hd i (mem_insert_self _ _) j (mem_insert_of_mem hj) _) hxi hxj
      rintro rfl
      exact hi hj
    have hc : (D \ S.biUnion Y) ∩ (D \ Y i) = D \ (Y i ∪ S.biUnion Y) := by
      ext x
      simp only [mem_inter, mem_sdiff, mem_union]
      tauto
    have hu : (D \ S.biUnion Y) ∪ (D \ Y i) = D := by
      ext x
      constructor
      · exact fun hx => (mem_union.mp hx).elim (fun h => (mem_sdiff.mp h).1) (fun h => (mem_sdiff.mp h).1)
      · intro hx
        by_cases hxi : x ∈ Y i
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, disjoint_left.mp hdisj hxi⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hxi⟩)
    have hh := h (D \ S.biUnion Y) (D \ Y i)
    rw [hc,hu] at hh
    rw [sum_insert hi, biUnion_insert]
    linarith only [hs,hh]

private theorem cmi_hole (μ : ProbabilityMeasure (α → Bool)) {D Y Z : Finset α}
    (hy : Y ⊆ D) (hz : Z ⊆ D) (hd : Disjoint Y Z) :
    cmi (shannon μ) Y Z (D \ (Y ∪ Z)) =
      (shannon μ (Y ∪ Z) - shannon μ Z) - (shannon μ D - shannon μ (D \ Y)) := by
  have h : Z ∪ D \ (Y ∪ Z) = D \ Y := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · exact mem_sdiff.mpr ⟨hz hx, disjoint_right.mp hd hx⟩
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun hy' =>
          (mem_sdiff.mp hx).2 (mem_union_left _ hy')⟩
    · intro hx
      obtain ⟨hxD,hxY⟩ := mem_sdiff.mp hx
      by_cases hxZ : x ∈ Z
      · exact mem_union_left _ hxZ
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hxD, fun h => (mem_union.mp h).elim hxY hxZ⟩)
  rw [cmi, h, union_sdiff_of_subset (union_subset hy hz)]
  ring

/-- Each hole is charged its Shannon information with the rest of the
finite record, conditionally on its own buffer. -/
theorem chain (μ : ProbabilityMeasure (α → Bool)) (D : Finset α) (S : Finset ι)
    (Y Z : ι → Finset α) (hy : ∀ i, Y i ⊆ D) (hz : ∀ i, Z i ⊆ D)
    (hd : ∀ i ∈ S, Disjoint (Y i) (Z i))
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Y i ∪ Z i) (Y j ∪ Z j)) :
    (∑ p : Pattern D, weight μ p *
        Real.log (weight μ p /
          (weight μ (rest (S.biUnion Y) p) * ∏ i ∈ S, factor μ (hy i) (hz i) p))) ≤
      ∑ i ∈ S, cmi (shannon μ) (Y i) (Z i) (D \ (Y i ∪ Z i)) := by
  have h := sum_removed_le (shannon_submodular μ) D S Y
    (fun i hi j hj hne => (hpair i hi j hj hne).mono subset_union_left subset_union_left)
  rw [sum_log_reference μ (S.biUnion Y) S Y Z hy hz]
  calc
    _ ≤ (∑ i ∈ S, (shannon μ (Y i ∪ Z i) - shannon μ (Z i))) -
        (∑ i ∈ S, (shannon μ D - shannon μ (D \ Y i))) := by linarith only [h]
    _ = _ := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i hi => (cmi_hole μ (hy i) (hz i) (hd i hi)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Entropy
end
