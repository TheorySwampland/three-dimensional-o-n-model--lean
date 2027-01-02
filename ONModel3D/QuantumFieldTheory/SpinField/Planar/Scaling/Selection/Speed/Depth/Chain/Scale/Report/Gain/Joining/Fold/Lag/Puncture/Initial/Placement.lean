module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Successor

/-! Keep the annular geometry at the prescribed polynomial thickness while using a common finite domain for all predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial

open Critical
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Relay.Layout (Placed)

variable {m N j d a : ℕ} {p : Site}

theorem position (hN : 2 ≤ N) (h : Placed m N j d p) : Expense.Position m (j^N) d p := by
  have hw := h.room.base
  have hj : 2 ≤ j := by have := h.large; omega
  have hj' : j ≤ j^N := le_self_pow₀ h.positive (by omega)
  have h₁ : j ≤ width m^j := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hw _)
  have h₂ : 2*j ≤ j^N := by
    refine (Nat.mul_le_mul_right _ hj).trans ?_
    rw [← sq]
    exact Nat.pow_le_pow_right h.positive hN
  have h₃ : Relay.Layout.size m j ≤ width m^(j^N) := by
    refine (Nat.mul_le_mul_right _ h₁).trans ?_
    rw [← pow_add,← two_mul]
    exact Nat.pow_le_pow_right (by omega) h₂
  refine ⟨h.room,h.limit.trans (h₃.trans (Nat.le_mul_of_pos_left _ (Block.width_pos _))),
    (le_add_of_nonneg_right (Nat.cast_nonneg d)).trans (h.bound.trans ?_),h.large.trans hj'⟩
  unfold TreeJet.Layout.smallBox
  exact Nat.cast_le.mpr (h₃.trans (Nat.le_mul_of_pos_left _ (by omega)))

theorem reduced (h : Placed m N j d p) (ha : a ≤ d)
    (h₀ : width m * (32*Survey.thickness 4 (j^N)) ≤ a) : Placed m N j a p :=
  ⟨h.exponent,h.large,⟨h.room.base,h₀⟩,
    (add_le_add le_rfl (Nat.cast_le.mpr ha)).trans h.bound⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial
end
