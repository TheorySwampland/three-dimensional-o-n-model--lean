module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Terminal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Represent each possible inner observation with the same private
product budget. The previous chain ring is one special case. -/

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

namespace Context

variable (h : Context K N R ρ book t j ε)
include h

noncomputable def frontBundle (hk : k < (Contact.form t).2.2 i+1)
    (z : κ) (w : (book.inner z).support) :
    Bundle K j (j*cost N j) ↑(core m N R t j i k) (h.front hk z w).read :=
  (h.front hk z w).bundle (Nat.mul_le_mul_right _ ((Fintype.card_fin _).trans_le (h.left z w)))

noncomputable def rearBundle (hk : k < (Contact.form t).2.2 i+1)
    (z : κ) (w : (book.outer z).support) :
    Bundle K j (j*cost N j) (cover m N R t j i k : Set Site)ᶜ (h.rear hk z w).read :=
  (h.rear hk z w).bundle (Nat.mul_le_mul_right _ ((Fintype.card_fin _).trans_le (h.right z w)))

noncomputable def childBundle (i : Chain (Contact.form t)) :
    Bundle K j (j*cost N j) ↑(core m N R t j i 0) (h.children i).read :=
  (h.children i).bundle (Nat.mul_le_mul_right _ (h.count _))

noncomputable def rootBundle :
    Bundle K j (j*cost N j) Set.univ h.root.read :=
  h.root.bundle (Nat.mul_le_mul_right _ (h.count _))

def mark (hk : k < (Contact.form t).2.2 i+1) :
    Kernel (↥(box (Survey.extentBox m j)) → A) (Output A (Layout.wall m N R t j i k)) :=
  sample K _ ((h.schedule.mark i k hk).within h.interior)

def previous (hk : k+1 < (Contact.form t).2.2 i+1) :
    Bundle K j (j*cost N j) ↑(core m N R t j i (k+1))
      (h.mark (show k < (Contact.form t).2.2 i+1 by omega)) :=
  (presented h.interior (h.schedule.mark i k (by omega))).bundle.mono
    (h.schedule.advance h.protection h.ratio (Nat.lt_succ_self k) hk)
    (Nat.le_mul_of_pos_left _ h.positive)

end Context

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
