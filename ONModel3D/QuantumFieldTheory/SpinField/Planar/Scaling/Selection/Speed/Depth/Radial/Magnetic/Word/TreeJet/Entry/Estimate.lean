module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Ordinary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert the item count into a sparse history test. In particular,
this applies to the thick replacement of every ready ordinary word. -/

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

variable [Nonempty A]

theorem family_sensed (hB : budget m N ≤ B) (hj : 25*width m ≤ j)
    {f : ι → Ring} (h : Family K j (cost N j) S D f) (hi : Fintype.card ι ≤ j) :
    Survey.Sensed K (j^B) j h.read.prob :=
  (h.bundle (Nat.mul_le_mul_right _ hi)).sensed.widen
    ((Nat.le_add_right ..).trans (paired hB hj))

theorem joined_sensed (hB : budget m N ≤ B) (hj : 25*width m ≤ j)
    (h : Bundle K j (j*cost N j) D P) (g : Bundle K j (j*cost N j) E Q)
    (hd : Disjoint D E) :
    Survey.Sensed K (j^B) j (P.join Q).prob :=
  (h.join g hd).sensed.widen (paired hB hj)

open Magnetic.Word.Geometry (Ready)
open Survey (Index)
open Contact (Words marks)
variable {w : Words t} {ε : ℝ}
local notation "M" => marks book t j w

theorem ordinary_sensed (hc : Meet.Mixing.Interior K) (h : Schedule m N R ρ book t j)
    (hw : Ready ε t j w) (hρ : 2*ρ.val ≤ ε) (hb : book.unit.val ≤ 1)
    (hB : budget m N ≤ B) (hj : 25*width m ≤ j) :
    Survey.Sensed K (j^B) j (ordinary hc h hw hρ hb).read.prob := by
  apply family_sensed hB hj
  change Fintype.card (Fin (M).length) ≤ j
  rw [Fintype.card_fin,Contact.marks_length]
  exact hw.length

theorem thin_opening (hc : Meet.Mixing.Interior K) (h : Schedule m N R ρ book t j)
    (hw : Ready ε t j w) (hg : 32 ≤ g*ρ.val)
    (hp : Contact.Parcel m g k j K M) (l : Index M)
    (hB : budget m N ≤ B)
    {V : Kernel (↥(box (Survey.extentBox m j)) → A) J}
    (hv : Exterior m N j (diameter ρ ((M).get l)) ((M).get l).1 V) :
    let z := h.indexed hw l
    let d := diameter ρ ((M).get l)
    Opening K B j (Layout.depth m (j^N) d) (Layout.reach m (j^N) d)
      (Layout.origin m (j^N) d ((M).get l).1) (z.within hc)
      (sample K (thin m g j ((M).get l)) (original hc h hw hg hp l).within) V :=
  opening hc (h.indexed hw l) hB ((original hc h hw hg hp l).bundle.mono
    (Set.Subset.refl _) (Nat.le_mul_of_pos_left _ (h.indexed hw l).positive)) hv

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
