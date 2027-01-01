module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An estimate on singleton pairs bounds all admissible cuts of
a fixed finite partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Plate

open Finset
open Refined.Valuation (Cut Grid Strips Separation four four_zero four_swap four_add)
open Refined.Refinement (Ignores gap_x gap_y gap_z)

variable {ι : Type*} [DecidableEq ι] {S U A B : Finset ι}
    {test : ι → ι → Prop} {p : Grid ι} {f : Finset ι → ℝ} {r : ℝ}

theorem split (d : Separation test (fun _ _ => False))
    (h : ∀ U i j, Cut test (· ⊆ S) U {i} {j} → |four f U {i} {j}| ≤ r)
    (e : Cut test (· ⊆ S) U A B) :
    |four f U A B| ≤ A.card * (B.card * r : ℝ) := by
  have hs : ∀ {U T : Finset ι}, T ⊆ S → U ⊆ T → U ⊆ S := fun h k => k.trans h
  have hi (U B : Finset ι) (i : ι) (c : Cut test (· ⊆ S) U B {i}) :
      |four f U B {i}| ≤ (B.card:ℝ)*r := by
    induction B using Finset.induction_on generalizing U with
    | empty => simp [four_zero]
    | @insert j B hj ih =>
      rw [four_add,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (abs_add_le ..).trans (add_le_add
        (ih U (c.restrict hs (subset_insert ..) Subset.rfl)) (h _ _ _ (c.last hj d)))
  induction A using Finset.induction_on generalizing U with
  | empty => simp [four_zero]
  | @insert i A ha ih =>
    rw [four_add,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (abs_add_le ..).trans (add_le_add (ih (e.restrict hs (subset_insert ..) Subset.rfl)) ?_)
    rw [four_swap]
    exact hi _ _ _ ((e.last ha d).swap d)

variable [Fintype ι]

def count (ι : Type*) [Fintype ι] : ℝ := Fintype.card ι * (Fintype.card ι : ℝ)

theorem many (d : Separation test (fun _ _ => False)) (hr : 0 ≤ r)
    (h : ∀ U i j, Cut test (· ⊆ S) U {i} {j} → |four f U {i} {j}| ≤ r)
    (e : Cut test (· ⊆ S) U A B) :
    |four f U A B| ≤ count ι * r := by
  rw [count,mul_assoc]
  refine (split d h e).trans ?_
  exact mul_le_mul (Nat.cast_le.mpr A.card_le_univ)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr B.card_le_univ) hr) (by positivity) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Plate
end
