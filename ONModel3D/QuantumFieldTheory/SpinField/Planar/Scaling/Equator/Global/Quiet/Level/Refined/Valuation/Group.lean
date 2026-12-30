module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Valuation.Rule
import Mathlib.Tactic.Ring

/-! An arbitrary pair of widely separated groups can be split
successively. The primitive on atoms therefore gives the same
four-term reading for any grouping and in any order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation

open Finset

variable {ι : Type*} [DecidableEq ι] {S U W : Finset ι} {i j k l : ι}
    {f g : Finset ι → ℝ}

variable {test wide : ι → ι → Prop} {ok : Finset ι → Prop} {q : ι → ι → Finset ι → ℝ}

variable {A B : Finset ι} {C : Finset ι → Finset ι → Finset ι → ℝ}

theorem Cut.peel_left (h : Cut wide ok U (insert i A) B)
    (hi : i ∉ A) (d : Separation test wide) :
    Cut wide ok (U ∪ A) {i} B := by
  have hl := (h.mono d).last hi d
  refine ⟨hl.valid,hl.left,hl.right,?_⟩
  intro a ha b hb
  rw [mem_singleton.mp ha]
  exact h.apart _ (mem_insert_self ..) b hb

theorem Cut.peel_right (h : Cut wide ok U A (insert i B))
    (hi : i ∉ B) (d : Separation test wide) :
    Cut wide ok (U ∪ B) A {i} := by
  have hl := ((((h.mono d).swap d).last hi d).swap d)
  refine ⟨hl.valid,hl.left,hl.right,?_⟩
  intro a ha b hb
  rw [mem_singleton.mp hb]
  exact h.apart a ha _ (mem_insert_self ..)

theorem Rule.first (h : Rule test ok C) (d : Separation test wide)
    (c : Cut wide ok U A {j}) :
    four (primitive wide (atom C)) U A {j} = C U A {j} := by
  induction A using Finset.induction_on generalizing U with
  | empty => rw [four_zero,h.empty (c.mono d)]
  | @insert i A hi ih =>
    have hc := c.peel_left hi d
    have he := hc.valid
    rw [union_singleton,union_singleton,insert_comm] at he
    have hh := (h.chain d).atom d (hc.apart i (mem_singleton_self _) j (mem_singleton_self _))
      he (disjoint_singleton_right.mp hc.left) (disjoint_singleton_right.mp hc.right)
    have ht : four (primitive wide (atom C)) (U ∪ A) {i} {j} = C (U ∪ A) {i} {j} := by
      rw [four,union_singleton,union_singleton,union_singleton,insert_comm]
      exact hh
    rw [four_add,h.add (c.mono d) hi,ht,ih (c.restrict h.sub (subset_insert ..) Subset.rfl)]

theorem Rule.grouped (h : Rule test ok C) (d : Separation test wide)
    (c : Cut wide ok U A B) :
    four (primitive wide (atom C)) U A B = C U A B := by
  induction B using Finset.induction_on generalizing U with
  | empty =>
    rw [four_swap,four_zero,h.swap (c.mono d),h.empty ((c.mono d).swap d)]
  | @insert i B hi ih =>
    have hl := c.restrict h.sub Subset.rfl (subset_insert i B)
    have hr := c.peel_right hi d
    rw [four_swap,h.swap (c.mono d),four_add,h.add ((c.mono d).swap d) hi,
      four_swap _ U B A,h.swap ((hl.mono d).swap d),
      four_swap _ (U ∪ B) {i} A,h.swap ((hr.mono d).swap d),ih hl,h.first d hr]

theorem primitive_empty (wide : ι → ι → Prop) (q : ι → ι → Finset ι → ℝ) :
    primitive wide q ∅ = 0 := by simp [primitive,sum,interaction]

theorem Rule.exists_primitive (h : Rule test ok C) (d : Separation test wide) :
    ∃ f : Finset ι → ℝ, f ∅ = 0 ∧
      ∀ U A B, Cut wide ok U A B → four f U A B = C U A B :=
  ⟨primitive wide (atom C),primitive_empty ..,fun _ _ _ c => h.grouped d c⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation
