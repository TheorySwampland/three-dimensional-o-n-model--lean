module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Route

/-! Insert a tuple of free variables into its recorded positions, keeping every paid position unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display

open Finset Function
open scoped Classical

variable {α ι : Type} {P : ι → Type} (π : α ↪ ι) (x : ∀ i, P i)
    (y : ∀ j, P (π j))

set_option maxHeartbeats 700000

def adjoin (i : ι) :=
  if h : ∃ j, π j = i then (h.choose_spec ▸ y h.choose : P i) else x i

theorem adjoin_at (j : α) : adjoin π x y (π j) = y j := by
  have h (k : α) (e : π k = π j) : (e ▸ y k : P (π j)) = y j := by
    obtain rfl := π.injective e
    rfl
  rw [adjoin,dite_eq_left (show ∃ k, π k = π j from ⟨j,rfl⟩)]
  exact h _ _

theorem adjoin_off (i : ι) (hi : ¬ ∃ j, π j = i) :
    adjoin π x y i = x i := dite_eq_right hi

variable [DecidableEq ι] [DecidableEq α]

theorem adjoin_update (j : α) (z : P (π j)) :
    adjoin π x (update y j z) = update (adjoin π x y) (π j) z := by
  funext i
  by_cases h : π j = i
  · subst i; rw [adjoin_at,update_self,update_self]
  rw [update_of_ne (Ne.symm h)]
  by_cases hi : ∃ k, π k = i
  · obtain ⟨k,rfl⟩ := hi
    rw [adjoin_at,adjoin_at,update_of_ne (show k ≠ j from fun e => h (congrArg π e.symm))]
  rw [adjoin_off _ _ _ i hi,adjoin_off _ _ _ i hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display
end
