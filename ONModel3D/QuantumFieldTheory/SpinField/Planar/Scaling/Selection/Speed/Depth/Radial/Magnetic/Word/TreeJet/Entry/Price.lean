module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sparse moments for the complete root and the unconditioned
outer-template products on either kind of input. -/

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
variable [Nonempty A] {r δ η : ℝ} {l : ℕ} {M : Model (↥(box (Survey.extentBox m j)) → A)}
    {V : Kernel (↥(box (Survey.extentBox m j)) → A) J}

include h

theorem root_sensed (hB : budget m N ≤ B) : Survey.Sensed K (j^B) j h.root.read.prob :=
  h.rootBundle.sensed.widen ((Nat.le_add_right ..).trans (paired hB h.large))

theorem product_sensed (hk : k < (Contact.form t).2.2 i+1)
    (hB : budget m N ≤ B) (z : κ) (w : (book.outer z).support)
    {P : Kernel (↥(box (Survey.extentBox m j)) → A) I} (u : Bundle K j (j*cost N j) ↑(core m N R t j i k) P) :
    Survey.Sensed K (j^B) j (((h.rear hk z w).read).join P).prob :=
  joined_sensed hB h.large (h.rearBundle hk z w) u
    (Set.disjoint_left.mpr fun _ hx hy => hx (Layout.nested hy))

theorem gram_sensed (hk : k < (Contact.form t).2.2 i+1)
    (hB : budget m N ≤ B) (z : κ) (w : (book.outer z).support)
    (y : κ) (v : (book.inner y).support) :
    Survey.Sensed K (j^B) j (((h.rear hk z w).read).join (h.front hk y v).read).prob :=
  h.product_sensed hk hB z w (h.frontBundle hk y v)

theorem children_sensed (i : Chain (Contact.form t))
    (hB : budget m N ≤ B) (z : κ) (w : (book.outer z).support) :
    Survey.Sensed K (j^B) j (((h.rear (i := i) (Nat.succ_pos _) z w).read).join
      (h.children i).read).prob :=
  h.product_sensed (Nat.succ_pos _) hB z w (h.childBundle i)

theorem previous_sensed (hk : k+1 < (Contact.form t).2.2 i+1)
    (hB : budget m N ≤ B) (z : κ) (w : (book.outer z).support) :
    Survey.Sensed K (j^B) j (((h.rear hk z w).read).join
      (h.mark (show k < (Contact.form t).2.2 i+1 by omega))).prob :=
  h.product_sensed hk hB z w (h.previous hk)

end Context

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
