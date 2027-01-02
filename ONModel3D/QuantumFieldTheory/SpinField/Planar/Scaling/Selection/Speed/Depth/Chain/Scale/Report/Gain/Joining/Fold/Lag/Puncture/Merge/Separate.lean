module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Domain
import Mathlib.Tactic.Linarith

/-! Keep every untouched exterior report outside the selected annulus. This uses the two physical reference lengths in the measured separation inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge

open Critical Finset Filter Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Relay.Layout (domain size Placed)
open Survey (Index shell thickness extentBox)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m N P j c g d l R : ℕ} {K : Channel (width m) A}
    {p : List Signal.Mark} {i : Index p} {z v : Site}
    {δ σ a e C D : ℝ}

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Meet.Erase (inputs)

local notation "Y" => shell m g (thickness 4 j)

theorem separate (h : Expense.Record K g j p) (i : Index p)
    (hp : Placed m N (c*j) R (p.get i).1)
    (hr : (g:ℝ)*R ≤ (p.get i).2.1) :
    ∀ b ∈ (univ : Finset (Index p)).erase i,
      (↑(inputs K ((Y) (p.get b)).2 ((Y) (p.get b)).1) : Set Site) ⊆
        (↑(TreeJet.Layout.outer m ((c*j)^N) R (p.get i).1) : Set Site)ᶜ := by
  intro b hb x hx h₀
  have h₁ := Survey.input_distance h.interior h.positive h.parcel.gaps.2.1
    (h.parcel.gaps.2.2.2 b).1 hx h.base
  have h₂ := mul_le_mul_of_nonneg_left (hp.room.limit h₀) (Nat.cast_nonneg (α := ℝ) g)
  rw [norm_sub_rev x] at h₂
  have h₃ := mul_le_mul_of_nonneg_left
    (norm_sub_le_norm_sub_add_norm_sub (p.get i).1 x (p.get b).1) (Nat.cast_nonneg (α := ℝ) g)
  have h₄ := h.parcel.gaps.2.2.1 i b (mem_erase.mp hb).1.symm
  linarith only [hr,h₁,h₂,h₃,h₄,Nat.cast_nonneg (α := ℝ) (p.get i).2.1,
    Nat.cast_nonneg (α := ℝ) (p.get b).2.1]

theorem close (h : Expense.Record K g j p) (i : Index p)
    (h₀ : (g:ℝ) * e < 3) (he : ‖v‖ ≤ (p.get i).2.1 * e) :
    ¬ distant g ((p.get i).1+v) (p.get i) := by
  have hd : (0:ℝ) < (p.get i).2.1 := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt (smaller h i))
  rw [distant,add_sub_cancel_left,not_le]
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_lt ?_
  rw [mul_comm ((p.get i).2.1:ℝ),← mul_assoc]
  exact mul_lt_mul_of_pos_right h₀ hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge
end
