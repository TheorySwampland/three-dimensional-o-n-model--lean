module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Subtree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Parameters shared by every position in one cut tree. Both template
ranks and every child family fit the same length budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

namespace Entry

open Critical Reference
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A I J ι : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype ι] [DecidableEq ι]
    {m n b c j : ℕ} {K : Channel (width m) A} {S : Finset Site} {D E : Set Site}
    {P : Kernel (↥S → A) I} {Q : Kernel (↥S → A) J}

open Layout (Placed Schedule budget core cover pin span sensor point diameter)
open Network
open Network.Diagram (Branch Chain)
open Magnetic.Word.Geometry (scene Allowed)
open Network.Flow.Mark (Book)
variable {N B g d k : ℕ} {p : Site} {R ρ : Spacing} {κ : Type} {F : Flow.Frame κ}
    {book : Book κ} {t : F.Tone} {i : Chain (Contact.form t)}
    {u : Cut.Atom (Contact.form t)}
local notation "W" => box (Survey.extentBox m j)

open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Spaced Margin apart_points)
open Stress.Insertion.Radial (Word)
variable {ε : ℝ}

structure Context (K : Channel (width m) A) (N : ℕ) (R ρ : Spacing) (book : Book κ)
    (t : F.Tone) (j : ℕ) (ε : ℝ) : Prop where
  schedule : Schedule m N R ρ book t j
  interior : Meet.Mixing.Interior K
  short : book.unit.val ≤ 1
  ratio : F.protect^2 < F.ratio.val
  protection : 32 ≤ F.protect
  room : 64 ≤ R.val*F.protect
  small : R.val ≤ 1/4
  inner : book.hi ≤ R.val/16
  sensor : 64*ρ.val ≤ R.val
  margin : Margin ε book.inner book.outer
  spread : 2*ρ.val ≤ ε
  large : 25*width m ≤ j
  branches : Fintype.card (Branch (Contact.form t)) ≤ j
  left : ∀ z, ∀ w : (book.inner z).support, w.val.val.length ≤ j
  right : ∀ z, ∀ w : (book.outer z).support, w.val.val.length ≤ j

namespace Context

variable (h : Context K N R ρ book t j ε)
include h

theorem positive : 1 ≤ j := by
  have := h.large
  have := Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
  omega

theorem sensor_le : ρ.val ≤ 1 := by linarith only [h.sensor,h.small]

theorem valid : Diagram.Valid F.protect F.ratio.val (scene t) :=
  Flow.valid_draw (by linarith only [h.protection]) (one_le_pow₀ F.period_gt.le) h.ratio
    (fun _ => rfl) t.val.property.1

theorem front (hk : k < (Contact.form t).2.2 i+1)
    (z : κ) (w : (book.inner z).support) :
    Family K j (cost N j) W ↑(core m N R t j i k)
      (template m N ρ book t j i k w.val.val w.val.val.point) := by
  refine array h.interior h.schedule h.spread h.short hk _ _ (h.margin.inner z w) ?_ ?_
  · exact fun a => (w.val.property a).2.le.trans (book.small.trans (by norm_num))
  intro a
  exact h.schedule.left h.short h.small h.sensor hk h.inner w.val (member _ _ a)

theorem rear (hk : k < (Contact.form t).2.2 i+1)
    (z : κ) (w : (book.outer z).support) :
    Family K j (cost N j) W (cover m N R t j i k : Set Site)ᶜ
      (template m N ρ book t j i k w.val.val w.val.val.outer) := by
  refine array h.interior h.schedule h.spread h.short hk _ _ (h.margin.outer z w)
    (fun a => (Flow.Pattern.inverted_high w.val a).2.le) ?_
  intro a x hx
  exact fun hy => disjoint_left.mp
    (h.schedule.right h.short h.small h.sensor hk w.val (member _ _ a)) hx hy

end Context

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
