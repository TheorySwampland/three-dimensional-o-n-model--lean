module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Join
import Mathlib.Tactic.Linarith

/-! Choose one exclusion radius from the last physical panel. All points of that panel lie in the excluded box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Critical Reference Network
open Stress.Fixed.Construction.Mesh.Root.Block (width mem_move_box)
open Network.Flow.Mark (Book)
open Relay.Layout (Context)
open scoped Classical

variable {A κ : Type} [Fintype A] {m N j B n : ℕ} {p : Site}
    {R ρ r : Spacing} {K : Channel (width m) A}
    {F : Flow.Frame κ} {b : Book κ} {ε : ℝ}
    (h : Context K N j B n p R ρ F b ε r)

local notation "Z" => Relay.Layout.level F.ratio r n
local notation "d" => Relay.Layout.height R Z

include h

theorem zone :
    (StatisticalMechanics.move p (box d) : Set Site)ᶜ ⊆
      (TreeJet.Layout.outer m (j^N) d p : Set Site)ᶜ ∧ 4*(d:ℝ) ≤ r.val*(B:ℝ)^n := by
  have hu := h.plan.zone n le_rfl
  constructor
  · apply Set.compl_subset_compl.mpr
    intro z hz
    exact (mem_move_box _ _ _).mpr ((hu.placed.room.limit hz).trans (half_le_self (Nat.cast_nonneg _)))
  have hv : (Z).val = r.val*(B:ℝ)^n := by
    change F.ratio.val^n*r.val = _
    rw [h.plan.ratio,mul_comm]
  rw [← hv]
  linarith only [Relay.Layout.height_le R Z,
    mul_le_mul_of_nonneg_right hu.small (Z).property.le, (Z).property]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
