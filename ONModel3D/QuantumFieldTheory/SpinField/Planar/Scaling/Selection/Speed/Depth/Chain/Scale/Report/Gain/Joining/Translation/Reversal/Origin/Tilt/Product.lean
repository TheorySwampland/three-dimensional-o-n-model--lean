module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Variation
import Mathlib.Tactic.Abel

/-! For each switched site decide which side is differenced. The first side stays at the old base while the second side retains the active sites already charged to the first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch

open Finset
open scoped Classical

variable {A B C : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]

theorem variation_pair (b : A → B → C)
    (hl : ∀ x y z, b (x-y) z = b x z - b y z)
    (hr : ∀ x y z, b x (y-z) = b x y - b x z)
    (f : Finset Site → A) (g : Finset Site → B) (E X : Finset Site) :
    variation (fun U => b (f U) (g U)) E X =
      ∑ Y ∈ X.powerset, b (variation f E Y) (variation g (E ∪ Y) (X \ Y)) := by
  induction X using Finset.induction_on generalizing f g with
  | empty => simp [variation_empty]
  | @insert i X hi ih =>
    have he : (fun U => b (f (insert i U)) (g (insert i U)) - b (f U) (g U)) =
        fun U => b (f U) (g (insert i U)-g U) +
          b (f (insert i U)-f U) (g (insert i U)) := by
      funext U
      rw [hl,hr]
      abel
    rw [variation_insert _ _ hi,he,
      variation_add (fun U => b (f U) (g (insert i U)-g U))
        (fun U => b (f (insert i U)-f U) (g (insert i U))),ih,ih,sum_powerset_insert hi]
    refine congrArg₂ (· + ·) (sum_congr rfl fun Y hY => ?_) (sum_congr rfl fun Y hY => ?_)
    · rw [keep hi (mem_powerset.mp hY),variation_insert g _ (notMem_mono sdiff_subset hi)]
    rw [remove hi,union_insert,variation_insert f _ (notMem_mono (mem_powerset.mp hY) hi),
      variation_shift]

theorem difference_pair (b : A → B → ℝ)
    (hl : ∀ x y z, b (x-y) z = b x z - b y z)
    (hr : ∀ x y z, b x (y-z) = b x y - b x z)
    (f : Finset Site → A) (g : Finset Site → B) (E X : Finset Site) :
    difference (fun U => b (f U) (g U)) E X =
      ∑ Y ∈ X.powerset, b (variation f E Y) (variation g (E ∪ Y) (X \ Y)) := by
  exact (variation_real _ _ _).symm.trans (variation_pair b hl hr f g E X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch
end
