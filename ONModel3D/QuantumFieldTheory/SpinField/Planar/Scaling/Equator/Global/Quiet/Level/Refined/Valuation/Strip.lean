module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Valuation.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A cut in one coordinate of a partition. The difference between
the full reading and the sum over consecutive pairs of strips is a
sum of charges whose two endpoints skip at least one strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation

open Finset

variable {ι : Type*} [DecidableEq ι] {S U W : Finset ι} {i j k l : ι}
    {f g : Finset ι → ℝ}

variable {test wide : ι → ι → Prop} {ok : Finset ι → Prop}

variable {A B : Finset ι} {C : Finset ι → Finset ι → Finset ι → ℝ}

structure Strips (ι : Type*) where
  last : ℕ
  label : ι → ℕ
  bounded : ∀ i, label i ≤ last

namespace Strips

variable (p : Strips ι)

def below (k : ℕ) (S : Finset ι) := S.filter fun i => p.label i < k
def level (k : ℕ) (S : Finset ι) := S.filter fun i => p.label i = k
def two (k : ℕ) (S : Finset ι) := p.level k S ∪ p.level (k+1) S

/-- A signed linear combination with all terms contained in at most
two consecutive strips. -/
def project (f : Finset ι → ℝ) (S : Finset ι) :=
  f (p.level 0 S) + ∑ k ∈ range p.last, (f (p.two k S) - f (p.level k S))

def gap (wide : ι → ι → Prop) : Prop :=
  ∀ i j, p.label i + 1 < p.label j → wide i j

omit [DecidableEq ι] in
theorem start (S : Finset ι) : p.below 1 S = p.level 0 S := by
  ext i
  simp [below,level,Nat.lt_one_iff]

omit [DecidableEq ι] in
theorem finish (S : Finset ι) : p.below (p.last+1) S = S :=
  filter_true_of_mem fun i _ => Nat.lt_succ_iff.mpr (p.bounded i)

theorem step (k : ℕ) (S : Finset ι) :
    p.level k S ∪ p.below k S = p.below (k+1) S := by
  ext i
  simp only [below,level,mem_union,mem_filter]
  by_cases h : i ∈ S
  · simp only [h,true_and]
    omega
  simp [h]

theorem split (k : ℕ) (S : Finset ι) :
    p.level k S ∪ p.below k S ∪ p.level (k+1) S = p.below (k+1+1) S := by
  rw [step,union_comm,step]

theorem cut (k : ℕ) (d : p.gap wide)
    (he : ∀ {U S}, ok S → U ⊆ S → ok U) (hs : ok S) :
    Cut wide ok (p.level k S) (p.below k S) (p.level (k+1) S) := by
  refine ⟨?_,disjoint_left.mpr ?_,disjoint_left.mpr ?_,?_⟩
  · rw [p.split]
    exact he hs (filter_subset ..)
  · intro i hi hj
    exact (mem_filter.mp hj).2.ne (mem_filter.mp hi).2
  · intro i hi hj
    exact Nat.ne_of_lt (Nat.lt_succ_self k) ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  · intro i hi j hj
    exact d i j (by rw [(mem_filter.mp hj).2]; exact Nat.succ_lt_succ (mem_filter.mp hi).2)

theorem project_sub (p : Strips ι) (f g : Finset ι → ℝ) :
    p.project (f-g) = p.project f - p.project g := by
  funext S
  simp only [Pi.sub_apply,project,Finset.sum_sub_distrib]
  ring

theorem telescope (f : Finset ι → ℝ) (S : Finset ι) :
    p.project f S - f S =
      ∑ k ∈ range p.last, four f (p.level k S) (p.below k S) (p.level (k+1) S) := by
  let g k := f (p.below (k+1) S)
  have h (k : ℕ) :
      four f (p.level k S) (p.below k S) (p.level (k+1) S) =
        (f (p.two k S) - f (p.level k S)) - (g (k+1) - g k) := by
    rw [four,split,step]
    unfold two g
    ring
  simp only [project,h,Finset.sum_sub_distrib]
  have ht : ∑ k ∈ range p.last, g (k+1) - ∑ k ∈ range p.last, g k = g p.last - g 0 := by
    rw [← Finset.sum_sub_distrib,Finset.sum_range_sub]
  rw [ht]
  dsimp only [g]
  rw [finish,start]
  ring

theorem primitive_sum (h : Rule test ok C) (d : Separation test wide)
    (hp : p.gap wide) (hs : ok S) :
    let f := primitive wide (atom C)
    p.project f S - f S =
      ∑ k ∈ range p.last, C (p.level k S) (p.below k S) (p.level (k+1) S) := by
  dsimp only
  rw [telescope]
  exact Finset.sum_congr rfl fun k _ => h.grouped d (p.cut k hp h.sub hs)

end Strips

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation
