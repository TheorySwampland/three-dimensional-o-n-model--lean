module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Port.Across
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Port.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Step
import Mathlib.Logic.Equiv.Set

/-! The horizontal pillow cuts inherit labels from a common row of columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open Balance.Heat.Board.Pillow (surface)
open Balance.Heat.Board.Pillow.Tile (inner)
open Pressure.Thermal.Pillow (alternate four)

variable (d a b c : ℕ+)

local notation "W" => alternate d a
local notation "H" => alternate b c
local notation "Y" => length H
local notation "D" => surface W H four
local notation "E" => surface W H (fourᶜ)

local notation "γ" => pairing W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl) 0

theorem portLabel_right (i : (D).Cut 0) :
    wholeEquiv W H (front W H ((E).bind 0 (γ i))) =
      right d a Y (pin a Y (mate Y (portLabel d a b c i))) := by
  cases hi : i.val.tile.2
  · rw [port_step W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl) i hi,
      portLabel_left d a b c i]
    simpa [portLabel,endIndex,hi,pin,mate,Balance.Joint.Column.Layer.bind] using
      next_left d a Y (inner.symm i.val.tile.1).2 (wholeEquiv W H (front W H ((D).bind 0 i))).2
  · have hf : (E).side (γ i).val = false := by
      change (!i.val.tile.2) = false
      rw [hi]
      rfl
    have hs := port_step W H (complementary (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)) (γ i) hf
    change wholeEquiv W H (front W H ((D).bind 0 ((γ).symm (γ i)))) =
      wholeEquiv W H (front W H ((E).bind 0 (γ i))) + (1,0) at hs
    rw [Equiv.symm_apply_apply, portLabel_left d a b c i] at hs
    apply add_right_cancel (b := (1,0))
    rw [← hs]
    simpa [portLabel,endIndex,hi,pin,mate,Balance.Joint.Column.Layer.bind] using
      (next_right d a Y (!(inner.symm i.val.tile.1).2)
        (wholeEquiv W H (front W H ((D).bind 0 i))).2).symm

/-- Add exactly the row labels that are absent from the horizontal pillow cuts. -/
theorem port :
    ∃ (O : Type) (_ : Fintype O) (τ : (D).Cut 0 ⊕ O ≃ Rim Y),
      ∀ i : (D).Cut 0,
        wholeEquiv W H (front W H ((D).bind 0 i)) = left d a Y (pin d Y (τ (.inl i))) ∧
        wholeEquiv W H (front W H ((E).bind 0 (γ i))) =
          right d a Y (pin a Y (mate Y (τ (.inl i)))) := by
  classical
  let S := Set.range (portLabel d a b c)
  let O := (Sᶜ : Set (Rim Y))
  let τ : (D).Cut 0 ⊕ O ≃ Rim Y :=
    ((Equiv.ofInjective (portLabel d a b c) (portLabel_injective d a b c)).sumCongr
      (Equiv.refl O)).trans (Equiv.Set.sumCompl S)
  exact ⟨O,inferInstance,τ,fun i => ⟨portLabel_left d a b c i, portLabel_right d a b c i⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
