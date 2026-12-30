module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Valuation.Strip
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Ring

/-! Restricting the windows to a fixed set commutes with projecting
in one coordinate. This gives commutation of projections for any two
coordinates, including coordinates of different grids. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation

open Finset

variable {ι : Type*} [DecidableEq ι] {S U W : Finset ι} {i j k l : ι}
    {f g : Finset ι → ℝ}

variable {test wide : ι → ι → Prop} {ok : Finset ι → Prop}

namespace Strips

variable (p q : Strips ι)

theorem project_add (f g : Finset ι → ℝ) :
    p.project (f+g) = p.project f + p.project g := by
  funext S
  simp only [Pi.add_apply,project,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

theorem project_zero : p.project 0 = 0 := by
  funext S
  simp [project]

theorem project_sum {β : Type*} (s : Finset β) (F : β → Finset ι → ℝ) :
    p.project (∑ i ∈ s, F i) = ∑ i ∈ s, p.project (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [project_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,project_add,ih]

omit [DecidableEq ι] in
theorem level_comm (i j : ℕ) (S : Finset ι) :
    q.level j (p.level i S) = p.level i (q.level j S) :=
  filter_comm _ _ _

theorem two_filter (k : ℕ) (S : Finset ι) :
    p.two k S = S.filter (fun i => p.label i = k ∨ p.label i = k+1) :=
  (filter_or ..).symm

theorem level_two (i j : ℕ) (S : Finset ι) :
    q.level j (p.two i S) = p.two i (q.level j S) := by
  rw [two_filter,two_filter]
  exact filter_comm _ _ _

theorem two_comm (i j : ℕ) (S : Finset ι) :
    q.two j (p.two i S) = p.two i (q.two j S) := by
  simp only [two_filter]
  exact filter_comm _ _ _

theorem project_level (f : Finset ι → ℝ) (j : ℕ) (S : Finset ι) :
    p.project (fun X => f (q.level j X)) S = p.project f (q.level j S) := by
  simp only [project,level_comm p q,level_two p q]

theorem project_two (f : Finset ι → ℝ) (j : ℕ) (S : Finset ι) :
    p.project (fun X => f (q.two j X)) S = p.project f (q.two j S) := by
  simp only [project,← level_two q p,two_comm p q]

theorem commute (f : Finset ι → ℝ) : p.project (q.project f) = q.project (p.project f) := by
  have he : q.project f = (fun S => f (q.level 0 S)) +
      ∑ k ∈ range q.last, ((fun S => f (q.two k S)) - (fun S => f (q.level k S))) := by
    funext S
    simp only [project,Pi.add_apply,Finset.sum_apply,Pi.sub_apply]
  rw [he,project_add,project_sum]
  funext S
  simp only [Pi.add_apply,Finset.sum_apply,project_sub,Pi.sub_apply,project_level,project_two]
  rfl

variable {A B : Finset ι}

theorem level_union (k : ℕ) (A B : Finset ι) :
    p.level k (A ∪ B) = p.level k A ∪ p.level k B := filter_union _ _ _

theorem two_union (k : ℕ) (A B : Finset ι) :
    p.two k (A ∪ B) = p.two k A ∪ p.two k B := by
  simp only [two_filter,filter_union]

theorem four_project (f : Finset ι → ℝ) (U A B : Finset ι) :
    four (p.project f) U A B =
      four f (p.level 0 U) (p.level 0 A) (p.level 0 B) +
      ∑ k ∈ range p.last, (four f (p.two k U) (p.two k A) (p.two k B) -
        four f (p.level k U) (p.level k A) (p.level k B)) := by
  simp only [four,project,level_union,two_union,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

def close (i j : ι) : Prop := p.label i ≤ p.label j+1 ∧ p.label j ≤ p.label i+1

theorem four_zero_of (h : ∀ (U' A' B' : Finset ι), U' ⊆ U → A' ⊆ A → B' ⊆ B →
    (∀ i ∈ A', ∀ j ∈ B', p.close i j) → four f U' A' B' = 0) :
    four (p.project f) U A B = 0 := by
  have hl (k : ℕ) : four f (p.level k U) (p.level k A) (p.level k B) = 0 := by
    refine h _ _ _ (filter_subset ..) (filter_subset ..) (filter_subset ..) ?_
    intro i hi j hj
    rw [close,(mem_filter.mp hi).2,(mem_filter.mp hj).2]
    exact ⟨Nat.le_succ _,Nat.le_succ _⟩
  have ht (k : ℕ) : four f (p.two k U) (p.two k A) (p.two k B) = 0 := by
    simp only [two_filter]
    refine h _ _ _ (filter_subset ..) (filter_subset ..) (filter_subset ..) ?_
    intro i hi j hj
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hj).2
    unfold close
    omega
  simp [four_project,hl,ht]

end Strips

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation
