module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Pattern
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed list of template positions is sampled on disjoint input
fields. This also covers inverted template rows. -/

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

def atom (t : F.Tone) (i : Chain (Contact.form t)) (k : ℕ) (w : Word)
    (y : Fin w.length → Point 2) (a : Fin w.length) : Cut.Atom (Contact.form t) :=
  .inr (i,k,y a,w.label a)

def template (m N : ℕ) (ρ : Spacing) (book : Book κ) (t : F.Tone) (j : ℕ)
    (i : Chain (Contact.form t)) (k : ℕ) (w : Word) (y : Fin w.length → Point 2)
    (a : Fin w.length) :=
  sensor m N ρ j (point book t j (atom t i k w y a))

theorem member (w : Word) (y : Fin w.length → Point 2) (a : Fin w.length) :
    atom t i k w y a ∈ Cut.points i k w y :=
  Multiset.mem_map.mpr ⟨a,Finset.mem_val.mpr (mem_univ _),rfl⟩

theorem array (hc : Meet.Mixing.Interior K) (h : Schedule m N R ρ book t j)
    (hρ : 2*ρ.val ≤ ε) (hb : book.unit.val ≤ 1)
    (hk : k < (Contact.form t).2.2 i + 1) (w : Word) (y : Fin w.length → Point 2)
    (hs : Spaced ε y) (hy : ∀ a, radius (y a) ≤ 4)
    (hd : ∀ a, ↑(Layout.field m N ρ j (point book t j (atom t i k w y a))) ⊆ D) :
    Family K j (cost N j) W D (template m N ρ book t j i k w y) := by
  have hu (a) : Allowed (atom t i k w y a) := ⟨hk,hy a⟩
  have hh := fun a => presented hc (h.leg _ (hu a))
  refine ⟨fun a => (hh a).mono (hd a) le_rfl,?_⟩
  intro a l hne
  have hv := apart_points F.ratio.property (scene t) i k (hs a l hne) (w.label a) (w.label l)
  have hz := Layout.field_apart (hu a) (hu l) (h.leg _ (hu a)).room (h.leg _ (hu l)).room hv hb hρ
  exact hz.mono (fun _ z => (hh a).localize z) (fun _ z => (hh l).localize z)

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
