module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Length
import Mathlib.Tactic.Ring

/-! Choose the actual signed words and retain each output at its own site and scale. -/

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
open Layout (Placed Schedule budget core cover pin span sensor point diameter)
open Network
open Network.Diagram (Branch Chain)
open Magnetic.Word.Geometry (scene Allowed)
open Network.Flow.Mark (Book)

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m j : ℕ} {K : Channel (width m) A}
    {N B d k : ℕ} {p : Site} {R ρ : Spacing} {κ : Type} {F : Flow.Frame κ}
    {book : Book κ} {t : F.Tone} {i : Chain (Contact.form t)}
    {u : Cut.Atom (Contact.form t)} {r δ η ε : ℝ}
local notation "W" => box (Survey.extentBox m j)
variable {M : Model (↥(box (Survey.extentBox m j)) → A)}
open QFTInfra.Foundation (Point radius)
open Stress.Insertion.Radial (Word)
open Cut (Atom)
variable {s k₀ d₀ l : ℕ} {a ξ D H : ℝ}

abbrev Jets (A : Type) (m N : ℕ) (ρ : Spacing) (book : Book κ) (t : F.Tone) (j : ℕ) :=
  ∀ u : Atom (Contact.form t), Output A (sensor m N ρ j (point book t j u)) → Direction

local notation "F₀" => Jets A m N ρ book t j
local notation "G₀" => Replace.Report A m N ρ book t j
variable (h : Context K N R ρ book t j ε) (hk : k < (Contact.form t).2.2 i+1)
    (f : Jets A m N ρ book t j) (g : Replace.Report A m N ρ book t j)

def reportWord (f : F₀) (w : Word) (y : Fin w.length → Point 2)
    (z : ∀ a, Output A (template m N ρ book t j i k w y a)) :=
  ∏ a, f (atom t i k w y a) (z a)

def left (v : κ) : Menu (↥(box (Survey.extentBox m j)) → A) where
  ι := ↥(book.inner v).support
  alphabet w := ∀ a, Output A (template m N ρ book t j i k w.val.val w.val.val.point a)
  w w := book.inner v w.val
  p w := (h.front hk v w).read
  f w := reportWord (i := i) (k := k) f w.val.val w.val.val.point
  g w := Replace.front h hk v w g

def right (v : κ) : Menu (↥(box (Survey.extentBox m j)) → A) where
  ι := ↥(book.outer v).support
  alphabet w := ∀ a, Output A (template m N ρ book t j i k w.val.val w.val.val.outer a)
  w w := book.outer v w.val * (w.val.val.scale book.base)⁻¹
  p w := (h.rear hk v w).read
  f w := reportWord (i := i) (k := k) f w.val.val w.val.val.outer
  g w := Replace.rear h hk v w g


variable (X : Atom (Contact.form t) → (↥(box (Survey.extentBox m j)) → A) → Direction)
    (u₀ : Contact.Slot t → Direction)
    (he : ∀ u : Cut.Atom (Contact.form t), Allowed u → ∀ a : support K (sensor m N ρ j (point book t j u)) ⊆ box (Survey.extentBox m j),
      X u = report (sample K (sensor m N ρ j (point book t j u)) a) (f u))

include he in
theorem point_display (w : Word) (y : Fin w.length → Point 2) {D : Set Site}
    (p : Family K j (cost N j) W D (template m N ρ book t j i k w y))
    (ha : ∀ a, Allowed (atom t i k w y a)) :
    display X u₀ (.word (Cut.points i k w y)) =
      report p.read (reportWord (i := i) (k := k) f w y) := by
  rw [display_word,Cut.points,Multiset.map_map]
  change (∏ a, X (atom t i k w y a)) = _
  refine Eq.trans ?_ (report_independent (fun a => sample K (template m N ρ book t j i k w y a) (p.item a).within)
    (fun a => f (atom t i k w y a)))
  exact prod_congr rfl fun a _ => he _ (ha a) (p.item a).within

include he

theorem left_value [Fintype κ] (v : κ) :
    display X u₀ ((Contact.wall book t i k).inside v) = (left h hk f g v).value := by
  change display X u₀ (Cut.Program.combine (fun w : (book.inner v).support => book.inner v w.val)
    (fun w => .word (Cut.points i k w.val.val w.val.val.point))) = _
  rw [display_combine]
  refine sum_congr rfl fun w _ => congrArg
    ((fun _ : ↥(box (Survey.extentBox m j)) → A => C (book.inner v w.val))*·) ?_
  exact point_display (i := i) (k := k) f X u₀ he w.val.val w.val.val.point (h.front hk v w)
    (fun a => ⟨hk,(w.val.property a).2.le.trans (book.small.trans (by norm_num))⟩)

theorem right_value [Fintype κ] (v : κ) :
    display X u₀ ((Contact.wall book t i k).outside v) = (right h hk f g v).value := by
  change display X u₀ (Cut.Program.combine
    (fun w : (book.outer v).support => book.outer v w.val * (w.val.val.scale book.base)⁻¹)
    (fun w => .word (Cut.points i k w.val.val w.val.val.outer))) = _
  rw [display_combine]
  refine sum_congr rfl fun w _ => congrArg
    ((fun _ : ↥(box (Survey.extentBox m j)) → A => C (book.outer v w.val * (w.val.val.scale book.base)⁻¹))*·) ?_
  exact point_display (i := i) (k := k) f X u₀ he w.val.val w.val.val.outer (h.rear hk v w)
    (fun a => ⟨hk,(Flow.Pattern.inverted_high w.val a).2.le⟩)
end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
