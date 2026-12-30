module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Setting
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! All inner template words give local atoms. The common leg unit is exactly a power of the chosen period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open QFTInfra.Foundation (Point radius)
open Flow.Frame (unit)
open Current.Multiple (norm_le_radius)

variable {κ : Type} {F : Frame κ} {u : ℝ}

/-- The choice of templates inside the prescribed local cube. -/
structure Placement (F : Frame κ) (u : ℝ) : Prop where
  lattice : ∃ m : ℤ, F.ends.unit.val = F.period^m
  localWord : ∀ i, ValidLocal F u (F.lowWord i)

theorem tuned_template (F : Frame κ) (p : Pattern)
    (h : ∃ m : ℤ, F.ends.unit.val = F.period^m) : F.Tuned (p.at F.ends.unit unit) := by
  obtain ⟨m,hm⟩ := h
  intro i
  refine tuned_of_power F (p := m) ?_
  change F.ends.unit.val * 1 = _
  rw [mul_one,hm]

theorem Placement.of_radius (h : Fit F) (hu : 1/3 ≤ u)
    (hl : ∃ m : ℤ, F.ends.unit.val = F.period^m)
    (hr : ∀ i j, radius ((F.ends.inner i).point j) < 1/12) : Placement F u := by
  refine ⟨hl,fun i => ⟨(h.inner i).legal _,tuned_template F _ hl,fun j => ?_⟩⟩
  change ‖(0:Point 2) + (1:ℝ) • (F.ends.inner i).point j‖ +
    F.protect * (F.ends.unit.val * 1) < u
  rw [one_smul,zero_add,mul_one]
  linarith only [h.tiny,hu,hr i j,norm_le_radius ((F.ends.inner i).point j)]

variable [Fintype κ]

/-- The response frame constructed from the chosen inner wall always
satisfies the placement condition. -/
theorem placement {a b : ℝ} (z : Setting κ a b) {l : ℕ} {K : ℝ} {hK : 0 ≤ K}
    (hb : b ≤ Mobius.Table.unit/2) (h : Fit (z.frame l K hK)) (hu : 1/3 ≤ u) :
    Placement (z.frame l K hK) u := by
  refine Placement.of_radius h hu ⟨-(l:ℤ),?_⟩ ?_
  · rw [zpow_neg,zpow_natCast]
    rfl
  have hr (i : Ends.Slot z.inner z.outer) (j : Fin (Ends.inward z.inner z.outer i).size) :
      radius ((Ends.inward z.inner z.outer i).point j) < 1/12 := by
    cases i with
    | inl i => exact (i.val.property j).2.trans_le (hb.trans (by unfold Mobius.Table.unit; norm_num))
    | inr i => exact Fin.elim0 j
  exact fun i => hr ((Fintype.equivFin (Ends.Slot z.inner z.outer)).symm i)

namespace Placement

variable (h : Placement F u) (η : Wide)

/-- The column of local template measures. -/
def column : (κ → ℝ) →L[ℝ] Mass F u :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i).smulRight
    (∑ j, F.ends.right i j • point η (⟨_,h.localWord j⟩ : Local F u))

theorem column_apply (x : κ → ℝ) :
    h.column η x = ∑ i, x i • ∑ j, F.ends.right i j • point η (⟨_,h.localWord j⟩ : Local F u) := by
  rw [column,_root_.sum_apply]
  rfl

open scoped Classical in
theorem column_single (i : κ) :
    h.column η (Pi.single i 1) =
      ∑ j, F.ends.right i j • point η (⟨_,h.localWord j⟩ : Local F u) := by
  rw [h.column_apply]
  simp [Pi.single_apply,ite_smul]

end Placement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
