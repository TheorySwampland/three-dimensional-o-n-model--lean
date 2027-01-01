module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Panel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For each signed template, the entire auxiliary field of each selected
point lies on the indicated side of the chain report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open Survey (thickness ring stop)
open scoped Classical

variable {A : Type} [Fintype A] {m j d L : ℕ} {K : Channel (width m) A} {p x : Site}

open Network
open Network.Diagram (Shape Data Chain Branch Node)
open Magnetic.Word.Geometry (scene loc unit scale Allowed)
open QFTInfra.Foundation (Point radius)
open Stress (position)
open Filter
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {t : F.Tone} {R : Spacing}
    {i : Chain (Contact.form t)} {k B N : ℕ} {T : ℝ}

open Network.Flow.Mark (Book)
variable {a : Signal.Mark} {g : ℕ} {ρ : Spacing} {b : Book κ}
    {u : Cut.Atom (Contact.form t)}

open Network.Diagram (first last size BranchInside)
open Network.Diagram.Forest (subtree children)
variable {v w : Branch (Contact.form t)}

namespace Schedule

variable (h : Schedule m N R ρ b t j) (hb : b.unit.val ≤ 1)
    (hR : R.val ≤ 1/4) (hρ : 64 * ρ.val ≤ R.val)
    (hk : k < (Contact.form t).2.2 i + 1)
include h hb hR hρ hk

theorem left (hz : b.hi ≤ R.val/16) (w : Eliminate.Label b.lo b.hi)
    (hu : u ∈ Cut.points i k w.val w.val.point) :
    field m N ρ j (point b t j u) ⊆ core m N R t j i k := by
  obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hu
  have he := (w.property a).2.le.trans hz
  have ha : Allowed (.inr (i,k,w.val.point a,w.val.label a) : Cut.Atom (Contact.form t)) :=
    ⟨hk,by linarith only [he,hR]⟩
  exact inside_template (h.mark i k hk).room (h.leg _ ha).room ha hb hρ he

theorem right (w : Mobius.Table.Outside)
    (hu : u ∈ Cut.points i k w.val w.val.outer) :
    Disjoint (field m N ρ j (point b t j u)) (cover m N R t j i k) := by
  obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hu
  have ha : Allowed (.inr (i,k,w.val.outer a,w.val.label a) : Cut.Atom (Contact.form t)) :=
    ⟨hk,(Flow.Pattern.inverted_high w a).2.le⟩
  exact outside_template (h.mark i k hk).room (h.leg _ ha).room ha hb hρ hR (w.val.outside a)

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
