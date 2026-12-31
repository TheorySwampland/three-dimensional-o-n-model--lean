module

public import Mathlib.Data.Finset.Update
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.BigOperators

/-! Sum over the letters on one support, keeping all other letters
fixed. On disjoint supports this operation factors exactly, even for
signed entries in a commutative ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Finset Function
open scoped Classical

variable {B X A I : Type*} [Fintype B] [CommSemiring A] {S T : Finset X}
    {f g : (X → B) → A} {U : I → Finset X} {F : I → (X → B) → A}

def sumOver (x : X → B) (S : Finset X) (f : (X → B) → A) :=
  ∑ y : ↥S → B, f (updateFinset x S y)

theorem sumOver_mul (x : X → B) (hd : Disjoint S T) (hf : DependsOn f S) (hg : DependsOn g T) :
    sumOver x (S ∪ T) (f*g) = sumOver x S f * sumOver x T g := by
  unfold sumOver
  rw [← Equiv.sum_comp (Equiv.piFinsetUnion (fun _ => B) hd), Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Pi.mul_apply]
  apply congrArg₂ (· * ·)
  · refine hf fun i hi => ?_
    have h : i ∈ S ∪ T := mem_union_left _ hi
    rw [updateFinset_def,updateFinset_def]
    simp only [dite_eq_left h,dite_eq_left (show i ∈ S from hi)]
    exact Equiv.piFinsetUnion_left _ hd hi h
  · refine hg fun i hi => ?_
    have h : i ∈ S ∪ T := mem_union_right _ hi
    rw [updateFinset_def,updateFinset_def]
    simp only [dite_eq_left h,dite_eq_left (show i ∈ T from hi)]
    exact Equiv.piFinsetUnion_right _ hd hi h

omit [Fintype B] in
theorem reads_prod (s : Finset I) (hf : ∀ i ∈ s, DependsOn (F i) (U i)) :
    DependsOn (∏ i ∈ s, F i) (s.biUnion U) := by
  intro a b h
  rw [Finset.prod_apply,Finset.prod_apply]
  exact prod_congr rfl fun i hi => hf i hi fun x hx => h x (mem_biUnion.mpr ⟨i,hi,hx⟩)

theorem sumOver_prod (x : X → B) (s : Finset I) (hf : ∀ i ∈ s, DependsOn (F i) (U i))
    (hd : (s : Set I).PairwiseDisjoint U) :
    sumOver x (s.biUnion U) (∏ i ∈ s, F i) = ∏ i ∈ s, sumOver x (U i) (F i) := by
  induction s using Finset.induction with
  | empty =>
    rw [biUnion_empty,prod_empty,prod_empty,sumOver,Fintype.sum_unique]
    rfl
  | insert i s hi ih =>
    have ht : Disjoint (U i) (s.biUnion U) := by
      refine disjoint_left.mpr fun y hy hz => ?_
      obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hz
      exact disjoint_left.mp (hd (mem_insert_self _ _) (mem_insert_of_mem hj)
        (fun he => hi (he.symm ▸ hj))) hy hz
    have hf' := fun j (hj : j ∈ s) => hf j (mem_insert_of_mem hj)
    rw [biUnion_insert,prod_insert hi,prod_insert hi,
      sumOver_mul x ht (hf i (mem_insert_self _ _)) (reads_prod s hf'),
      ih hf' (hd.subset (coe_subset.mpr (subset_insert i s)))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
