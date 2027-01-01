module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Thin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read every ordinary word on its existing ordered list of marks.
Distinct thick sensors have disjoint bottom inputs. -/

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

open Magnetic.Word.Geometry (Ready)
open Survey (Index)
open Contact (Words marks)
variable {w : Words t} {ε : ℝ}
local notation "M" => marks book t j w

theorem ordinary (hc : Meet.Mixing.Interior K) (h : Schedule m N R ρ book t j)
    (hw : Ready ε t j w) (hρ : 2*ρ.val ≤ ε) (hb : book.unit.val ≤ 1) :
    Family K j (cost N j) W Set.univ (fun l : Index M => sensor m N ρ j ((M).get l)) :=
  ⟨fun l => (presented hc (h.indexed hw l)).mono (Set.subset_univ _) le_rfl,
    fun _ _ hne => h.pairwise hw hc hρ hb hne⟩

theorem original (hc : Meet.Mixing.Interior K) (h : Schedule m N R ρ book t j)
    (hw : Ready ε t j w) (hg : 32 ≤ g*ρ.val)
    (hp : Contact.Parcel m g k j K M) (l : Index M) :
    Single K j (cost N j) W ↑(Layout.central m N ρ j ((M).get l))
      (thin m g j ((M).get l)) := by
  refine thin_single hc (h.indexed hw l) hg (hp.gaps.2.2.2 l).1 ?_
  rw [Layout.located hw]
  exact h.original _ (hw.safe.allowed _ (Target.atom_mem l))

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
