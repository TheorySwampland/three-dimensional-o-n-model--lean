module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Sequence

/-! Decompose the fine word into full mother cells and the remaining
fine letters. Each private report travels with its own input cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group grid)
open Meet.Reading (project)
open Critical.Cut (box_subset)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical

namespace Tile

variable {A B U Θ : Type} {m r n R R' : ℕ}

abbrev Sample (A U : Type) (n r : ℕ) := Word A n × Word U r
abbrev Extra (A : Type) (m r n : ℕ) := ↥(box n \ box (combine r m)) → A

def separate (h : combine r m ≤ n) :
    Word A n ≃ Word (Word A m) r × Extra A m r n :=
  ((Passage.partition (box_subset h)).trans (Equiv.prodComm _ _)).trans
    (Equiv.prodCongr (group A r m) (Equiv.refl _))

def record (h : combine r m ≤ n) :
    Sample A U n r ≃ Word (Word A m × U) r × Extra A m r n where
  toFun x := (weave (separate h x.1).1 x.2,(separate h x.1).2)
  invFun y := ((separate h).symm (Prod.fst ∘ y.1,y.2),Prod.snd ∘ y.1)
  left_inv x := by
    refine Prod.ext ?_ rfl
    exact (separate h).symm_apply_apply x.1
  right_inv y := by
    have he := (separate h).apply_symm_apply (Prod.fst ∘ y.1,y.2)
    have hx := congrArg Prod.snd he
    have hy := congrArg (fun w => weave w (Prod.snd ∘ y.1)) (congrArg Prod.fst he)
    exact Prod.ext hy hx

theorem overwrite (h : combine r m ≤ n) (x z : Sample A U n r) (i : ↥(box r)) :
    ∃ y, (record h y).2 = (record h x).2 ∧ (record h y).1 i = (record h z).1 i ∧
      ∀ k, k ≠ i → (record h y).1 k = (record h x).1 k := by
  refine ⟨(record h).symm (Function.update (record h x).1 i ((record h z).1 i),(record h x).2),?_⟩
  rw [Equiv.apply_symm_apply]
  exact ⟨rfl,Function.update_self ..,fun _ hk => Function.update_of_ne hk ..⟩

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
