module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Domain.Record
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The enlarged record places the thinner, original observations in the actual measuring box. It also locates every bare mark in the same box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Domain

open Critical Network Filter Reference Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Allowed Ready)
open Survey (Index shell thickness extentBox)
open TreeJet.Layout (Placed Fits point diameter smallBox)
open Contact (marks Words)
open Reconcile.Transport (Position)
open scoped Classical Topology

variable {κ A : Type} [Fintype A] {F : Flow.Frame κ} {b : Book κ}
    {m g j J j' : ℕ} {K : Channel (width m) A} {ρ : Spacing}
    {ε : ℝ} {t : F.Tone} {u : Words t} {v : List Signal.Mark} {y : Site}
local notation "β" => (width m : ℝ)

variable {S : Finset Site}

theorem thickness_le (hj : j ≤ J) : thickness 4 j ≤ thickness 4 J :=
  Nat.pow_le_pow_left (max_le_max le_rfl hj) _

theorem diameter_le (h : Expense.Record K g J v) (hj : j ≤ J) (i : Index v) :
    width m * (g*thickness 4 j) ≤ (v.get i).2.1 :=
  (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (thickness_le hj))).trans
    (h.parcel.gaps.2.2.2 i).1

theorem sites (h : Expense.Record K g J v) (hj : j ≤ J) (hJ : J ≤ 2*j)
    (hS : box (extentBox m (2*j)) ⊆ S) :
    Survey.sites K (TreeJet.Entry.thin m g j) v ⊆ S := by
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  have ha := Survey.support_width h.interior h.base h.positive
    (pow_pos (zero_lt_one.trans_le (le_max_left 1 j)) 4) (diameter_le h hj i) hi
  have hz := (h.position i).center_le
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (h.upper i)
  apply hS
  apply mem_box_norm.mpr
  refine le_trans (b := (extentBox m J:ℝ)) ?_
    (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (width_pos m) hJ)))
  unfold smallBox at hz
  unfold extentBox
  push_cast at hz hu ⊢
  linarith only [ha,hz,hu]

theorem marked (h : Expense.Record K g J v) (hj : j ≤ J) (hJ : J ≤ 2*j)
    (hS : box (extentBox m (2*j)) ⊆ S) (i : Index v) :
    (v.get i).1 ∈ S :=
  sites h hj hJ hS (Survey.included K _ v i (by simp [Survey.support]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Domain
end
