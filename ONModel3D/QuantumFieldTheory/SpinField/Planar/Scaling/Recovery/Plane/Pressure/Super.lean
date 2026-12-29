module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Increase
import Mathlib.Tactic.Linarith

/-! The gain of adding pairwise disjoint blocks dominates the sum
of their gains against the original pressure background. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure

open Finset StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {T : Type} [DecidableEq T]

private theorem bond_nonneg (A : Finset T) : 0 ≤ bond A := by
  intro e
  unfold bond
  split
  · exact betaChi_pos.le
  · exact le_rfl

private theorem bond_mono {A B : Finset T} (hAB : A ⊆ B) : bond A ≤ bond B := by
  intro e
  by_cases ha : e.1 ∈ A
  · simp only [bond,ite_eq_left ha,ite_eq_left (hAB ha),le_refl]
  · have h := bond_nonneg B e
    simpa only [bond,ite_eq_right ha,Pi.zero_apply] using h

private theorem bond_union {A B : Finset T} (hd : Disjoint A B) :
    bond (A ∪ B) = bond A + bond B := by
  funext e
  by_cases ha : e.1 ∈ A
  · have hb : e.1 ∉ B := fun h => disjoint_left.mp hd ha h
    simp only [bond,Pi.add_apply,ite_eq_right hb,mem_union,ha,true_or,ite_true,add_zero]
  · by_cases hb : e.1 ∈ B
    · simp only [bond,Pi.add_apply,ite_eq_right ha,mem_union,hb,or_true,ite_true,zero_add]
    · simp only [bond,Pi.add_apply,mem_union,ha,hb,or_self,ite_false,add_zero]

variable [AddCommGroup T] [Fintype T]

private theorem gain_mono (p : Site →+ T) (A B P : Finset T) (hd : Disjoint B P) :
    value p (A ∪ P) - value p A ≤ value p ((A ∪ B) ∪ P) - value p (A ∪ B) := by
  let D := P \ A
  have hAD : Disjoint A D := disjoint_sdiff
  have hABD : Disjoint (A ∪ B) D :=
    disjoint_union_left.mpr ⟨hAD,hd.mono_right sdiff_subset⟩
  have hUnion {U : Finset T} (hAU : A ⊆ U) : U ∪ D = U ∪ P := by
    ext x
    by_cases hx : x ∈ A
    · have hu := hAU hx
      simp only [mem_union,hu,true_or]
    · simp only [D,mem_sdiff,mem_union,hx,not_false_eq_true,and_true]
  have h := increase Prod.fst (tip p) (bond_nonneg A) (bond_nonneg D)
    (bond_mono (show A ⊆ A ∪ B from subset_union_left))
  rw [← bond_union hAD, ← bond_union hABD] at h
  change partition p (A ∪ D) * partition p (A ∪ B) ≤
    partition p ((A ∪ B) ∪ D) * partition p A at h
  rw [hUnion Subset.rfl,hUnion subset_union_left] at h
  have hl := Real.log_le_log
    (mul_pos (partition_pos p (A ∪ P)) (partition_pos p (A ∪ B))) h
  rw [Real.log_mul (partition_pos p (A ∪ P)).ne' (partition_pos p (A ∪ B)).ne',
    Real.log_mul (partition_pos p ((A ∪ B) ∪ P)).ne' (partition_pos p A).ne'] at hl
  unfold value
  linarith only [hl]

theorem gain_sum (p : Site →+ T) (A : Finset T) {ι : Type} (s : Finset ι)
    (P : ι → Finset T) (hd : (s : Set ι).PairwiseDisjoint P) :
    (∑ i ∈ s, (value p (A ∪ P i) - value p A)) ≤
      value p (A ∪ s.biUnion P) - value p A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : (s : Set ι).PairwiseDisjoint P :=
      fun _ hx _ hy hxy => hd (mem_insert_of_mem hx) (mem_insert_of_mem hy) hxy
    have hd' : Disjoint (s.biUnion P) (P i) := by
      apply Disjoint.symm
      rw [disjoint_biUnion_right]
      intro j hj
      exact hd (mem_insert_self i s) (mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
    have h := gain_mono p A (s.biUnion P) (P i) hd'
    rw [sum_insert hi,biUnion_insert,show A ∪ (P i ∪ s.biUnion P) = (A ∪ s.biUnion P) ∪ P i by ac_rfl]
    linarith only [h,ih hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure
