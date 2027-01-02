module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Difference

/-! Recover a family from its finite differences and compose two disjoint batches of switches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Branch

open Finset
open scoped Classical

variable {E X Y : Finset Site} {i : Site}

theorem recover (f : Finset Site → ℝ) (E X : Finset Site) :
    (∑ Y ∈ X.powerset, difference f E Y) = f (E ∪ X) := by
  refine Eq.trans ?_ (Selection.Reference.Gas.difference.total (fun U => f (E ∪ U)) X)
  refine sum_congr rfl fun Y _ => sum_congr rfl fun U hU => ?_
  rw [card_sdiff_of_subset (mem_powerset.mp hU)]

theorem empty (f : Finset Site → ℝ) (E : Finset Site) : difference f E ∅ = f E := by
  rw [← variation_real,variation_empty]

theorem change (f : Finset Site → ℝ) (E : Finset Site) (hi : i ∉ X) :
    difference f E (insert i X) = difference f (insert i E) X - difference f E X := by
  rw [← variation_real,variation_insert _ _ hi,← variation_real,← variation_real]
  rw [← variation_shift]
  simp only [variation,smul_sub,sum_sub_distrib]

theorem together (f : Finset Site → ℝ) (E : Finset Site) (h : Disjoint X Y) :
    difference (fun U => difference f U Y) E X = difference f E (X ∪ Y) := by
  induction X using Finset.induction_on generalizing E with
  | empty => rw [empty,empty_union]
  | @insert i X hi ih =>
    have hj : i ∉ Y := disjoint_left.mp h (mem_insert_self _ _)
    have hd : Disjoint X Y := h.mono_left (subset_insert i X)
    rw [change _ _ hi,ih _ hd,ih _ hd,insert_union,change _ _ (by simp [hi,hj])]

theorem recombine (f : Finset Site → ℝ) (E : Finset Site) (h : Disjoint X Y) :
    (∑ U ∈ X.powerset, difference f E (U ∪ Y)) = difference f (E ∪ X) Y := by
  refine Eq.trans ?_ (recover (fun S => difference f S Y) E X)
  exact sum_congr rfl fun U hu => (together f E (h.mono_left (mem_powerset.mp hu))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Branch
end
