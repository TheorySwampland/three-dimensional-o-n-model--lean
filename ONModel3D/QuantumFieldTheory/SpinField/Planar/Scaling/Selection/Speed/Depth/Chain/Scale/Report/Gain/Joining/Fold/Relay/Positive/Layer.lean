module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Input
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A common thick observation and its interior calibration record
fit simultaneously into the relay box and the ordinary expense box.
Only the first of those boxes bears the full exterior experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Reference TreeJet Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (extentBox)
open scoped Classical

structure Layer (m N j d D : ℕ) (p : Site) : Prop where
  place : Layout.Placed m N j D p
  source : Expense.Position m j d p
  gap : 16*d ≤ D
  high : D ≤ width m * width m^j

namespace Layer

variable {A I : Type} [Fintype A] [Fintype I] {m N j d D k B : ℕ} {p : Site}
    {K : Channel (width m) A} (h : Layer m N j d D p) (hc : Meet.Mixing.Interior K)

local notation "S" => box (extentBox m j)
local notation "Z" => Layout.domain m j
local notation "Y" => TreeJet.Layout.report m (j^N) D p
local notation "O" => TreeJet.Layout.outer m j d p
local notation "U" => TreeJet.Layout.inner m (j^N) D p
local notation "W" => TreeJet.Layout.outer m (j^N) D p
local notation "b" => Entry.cost N j

include h

theorem larger : S ⊆ Z := by
  have hw := width_pos m
  have hj := h.place.large
  exact Critical.Cut.box_subset (Nat.mul_le_mul_right _ (by omega))

theorem nested : O ⊆ U := by
  intro x hx
  have hg : 16*(d:ℝ) ≤ D := by exact_mod_cast h.gap
  exact h.place.room.within ((h.source.room.limit hx).trans
    (by linarith only [hg,Nat.cast_nonneg (α := ℝ) d]))

theorem window : W ⊆ S := by
  intro x hx
  have ht : D + TreeJet.Layout.smallBox m j ≤ extentBox m j := by
    refine (Nat.add_le_add_right h.high _).trans ?_
    rw [TreeJet.Layout.smallBox,extentBox,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  exact mem_box_norm.mpr ((norm_le_norm_sub_add x p).trans ((add_le_add
    (h.place.room.limit hx) h.source.nearby).trans
      ((add_le_add (half_le_self (Nat.cast_nonneg (α := ℝ) D)) le_rfl).trans (by exact_mod_cast ht))))

include hc

theorem within : Entry.support K Y ⊆ S :=
  fun _ hx => h.window (TreeJet.Layout.inputs_sides hc hx).1

def target := Entry.sample K Y (h.within hc)

theorem exterior : (h.target hc).Uses (O : Set Site)ᶜ :=
  (Entry.sample_uses _).mono fun _ hx hy => (TreeJet.Layout.inputs_sides hc hx).2 (h.nested hy)

theorem pull : Pull h.larger (h.target hc) (h.place.sample hc) :=
  Pull.sample _ _ _ _ _

theorem middle :
    Entry.Single K j b Z ↑U (TreeJet.Layout.report m j d p) := by
  have hs := h.source.packet hc
  have hb : Entry.cost 1 j ≤ b := Nat.pow_le_pow_right h.place.positive
    (by have := h.place.exponent; omega)
  exact ⟨hs.depth,hs.card.trans hb,hs.within.trans h.larger,hs.localize.trans
    (coe_subset.mpr h.nested)⟩

def relay := Entry.sample K (TreeJet.Layout.report m j d p) (h.middle hc).within

theorem pull_relay : Pull h.larger (h.source.read hc) (h.relay hc) :=
  Pull.sample _ _ _ _ _

end Layer
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
end
