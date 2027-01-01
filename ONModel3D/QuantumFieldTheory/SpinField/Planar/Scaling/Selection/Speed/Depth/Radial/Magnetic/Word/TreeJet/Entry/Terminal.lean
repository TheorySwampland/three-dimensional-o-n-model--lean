module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Threshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A branch exports its final chain ring, or its thick sensor when it
is a true leg. This is the only record consumed at its parent. -/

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

def terminal (m N : ℕ) (R ρ : Spacing) (book : Book κ) (t : F.Tone) (j : ℕ) :
    Branch (Contact.form t) → Ring
  | .inl l => sensor m N ρ j (point book t j (.inl l))
  | .inr i => Layout.wall m N R t j i ((Contact.form t).2.2 i)

abbrev group (t : F.Tone) (parent : Option (Branch (Contact.form t))) :=
  Diagram.Forest.children F.protect F.ratio.val (scene t) univ parent

namespace Context

variable (h : Context K N R ρ book t j ε)
include h

theorem last (v : Branch (Contact.form t)) :
    Single K j (cost N j) W (Layout.band t j v) (terminal m N R ρ book t j v) := by
  cases v with
  | inl l =>
    have hv := h.schedule.leg (.inl l) (by trivial)
    exact (presented h.interior hv).mono (Layout.band_leg h.sensor_le h.short hv.room) le_rfl
  | inr i =>
    have hk := Nat.lt_succ_self ((Contact.form t).2.2 i)
    have hv := h.schedule.mark i _ hk
    exact (presented h.interior hv).mono
      (Layout.band_cover (h.small.trans (by norm_num)) hk hv.room) le_rfl

theorem count (p : Option (Branch (Contact.form t))) : Fintype.card ↥(group t p) ≤ j := by
  rw [Fintype.card_coe]
  exact (card_le_univ _).trans h.branches

theorem family (p : Option (Branch (Contact.form t)))
    (hd : ∀ v ∈ group t p, Layout.band t j v ⊆ D) :
    Family K j (cost N j) W D (fun v : ↥(group t p) => terminal m N R ρ book t j v) := by
  refine ⟨fun v => (h.last v).mono (hd _ v.property) le_rfl,?_⟩
  intro a l hn
  have hh := Layout.sibling (j := j) h.valid h.protection h.ratio a.property l.property
    (fun e => hn (Subtype.ext e))
  exact disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp hh
    ((h.last a).localize hx) ((h.last l).localize hy)

theorem root :
    Family K j (cost N j) W Set.univ
      (fun v : ↥(group t none) => terminal m N R ρ book t j v) :=
  h.family none (fun _ _ => Set.subset_univ _)

theorem children (i : Chain (Contact.form t)) :
    Family K j (cost N j) W ↑(core m N R t j i 0)
      (fun v : ↥(group t (some (.inr i))) => terminal m N R ρ book t j v) :=
  h.family _ fun _ hv => Layout.band_inside (h.schedule.mark i 0 (Nat.succ_pos _)).room
    h.protection h.room (Diagram.Forest.child_inside hv)

end Context

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
