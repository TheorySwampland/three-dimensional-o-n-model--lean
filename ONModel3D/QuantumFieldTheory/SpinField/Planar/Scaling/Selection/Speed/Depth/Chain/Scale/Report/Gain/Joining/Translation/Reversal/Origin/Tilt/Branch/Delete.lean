module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Branch.Change
import Mathlib.Tactic.Ring

/-! Leave every untested position active. Removing a site from the base subtracts exactly the mixed difference with that additional site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Branch

open Finset
open scoped Classical

variable {V D A : Finset Site} {i : Site}

theorem erase_one (f : Finset Site → ℝ) (hi : i ∈ V) (ha : i ∉ A) (hd : i ∉ D) :
    difference f (V \ (A ∪ insert i D)) A =
      difference f (V \ (A ∪ D)) A -
        difference f (V \ (insert i A ∪ D)) (insert i A) := by
  have he : insert i (V \ (insert i A ∪ D)) = V \ (A ∪ D) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [hi,ha,hd]
    simp [hj]
  rw [change _ _ ha,he,union_insert,insert_union,sub_sub_cancel]

theorem delete (f : Finset Site → ℝ) (hd : D ⊆ V) (ha : Disjoint A D) :
    difference f (V \ (A ∪ D)) A =
      ∑ Y ∈ D.powerset, (-1:ℝ)^Y.card * difference f (V \ (A ∪ Y)) (A ∪ Y) := by
  induction D using Finset.induction_on generalizing A with
  | empty => simp
  | @insert i D hi ih =>
    have hV := (subset_insert i D).trans hd
    have hA : i ∉ A := disjoint_right.mp ha (mem_insert_self _ _)
    have he : Disjoint A D := ha.mono_right (subset_insert i D)
    have hf : Disjoint (insert i A) D := disjoint_insert_left.mpr ⟨hi,he⟩
    rw [erase_one f (hd (mem_insert_self _ _)) hA hi,ih hV he,ih hV hf,
      sum_powerset_insert hi,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun Y hY => ?_
    rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hY) hi),
      union_insert,insert_union,pow_succ]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Branch
end
