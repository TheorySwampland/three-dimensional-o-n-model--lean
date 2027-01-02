module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Presence
import Mathlib.Tactic.Abel

/-! Take an alternating difference of a vector valued table without choosing a scalar test. The base set stays in place during all insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch

open Finset
open scoped Classical

variable {A : Type*} [AddCommGroup A] [Module ℝ A]
    {i : Site} {E X : Finset Site}

def variation (f : Finset Site → A) (E X : Finset Site) :=
  ∑ Y ∈ X.powerset, (-1:ℝ)^(X \ Y).card • f (E ∪ Y)

theorem variation_empty (f : Finset Site → A) (E : Finset Site) :
    variation f E ∅ = f E := by simp [variation]

theorem variation_add (f g : Finset Site → A) (E X : Finset Site) :
    variation (fun U => f U + g U) E X = variation f E X + variation g E X := by
  simp only [variation,smul_add,sum_add_distrib]

theorem variation_shift (f : Finset Site → A) (E X : Finset Site) (i : Site) :
    variation (fun U => f (insert i U)) E X = variation f (insert i E) X := by
  refine sum_congr rfl fun Y _ => ?_
  rw [insert_union]

theorem keep (hi : i ∉ X) {Y : Finset Site} (hy : Y ⊆ X) :
    insert i X \ Y = insert i (X \ Y) := by
  have hv := notMem_mono hy hi
  ext z
  by_cases hz : z = i
  · subst z
    simp [hv]
  simp [hz]

theorem remove (hi : i ∉ X) (Y : Finset Site) :
    insert i X \ insert i Y = X \ Y := by
  ext z
  by_cases hz : z = i
  · subst z
    simp [hi]
  simp [hz]

theorem variation_insert (f : Finset Site → A) (E : Finset Site) (hi : i ∉ X) :
    variation f E (insert i X) = variation (fun U => f (insert i U) - f U) E X := by
  rw [variation,variation,sum_powerset_insert hi,← sum_add_distrib]
  refine sum_congr rfl fun Y hY => ?_
  rw [keep hi (mem_powerset.mp hY),remove hi,card_insert_of_notMem
    (notMem_mono sdiff_subset hi),pow_succ,mul_neg_one,neg_smul,smul_sub,union_insert]
  abel

theorem variation_real (f : Finset Site → ℝ) (E X : Finset Site) :
    variation f E X = difference f E X := by simp only [variation,difference,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch
end
