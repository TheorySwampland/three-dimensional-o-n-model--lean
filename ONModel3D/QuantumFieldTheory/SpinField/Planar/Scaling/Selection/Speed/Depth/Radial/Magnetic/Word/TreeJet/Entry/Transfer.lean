module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Hidden
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Estimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the production comparison with the three kinds of mark inputs.
Only the exterior observation is supplied by the surrounding tree. -/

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

theorem transfer (hk : k < (Contact.form t).2.2 i+1)
    (hB : budget m N ≤ B) (hm : Transferable K B j l r δ η M)
    {P : Kernel (↥(box (Survey.extentBox m j)) → A) I} (u : Bundle K j (j*cost N j) ↑(core m N R t j i k) P)
    (hv : Exterior m N j (span R t j i k) (pin t j i) V) :
    M.Accurate (h.mark hk) P V l r δ η :=
  accurate h.interior (h.schedule.mark i k hk) hB u hv hm

theorem front_accurate (hk : k < (Contact.form t).2.2 i+1)
    (hB : budget m N ≤ B) (hm : Transferable K B j l r δ η M)
    (z : κ) (w : (book.inner z).support)
    (hv : Exterior m N j (span R t j i k) (pin t j i) V) :
    M.Accurate (h.mark hk) (h.front hk z w).read V l r δ η :=
  h.transfer hk hB hm (h.frontBundle hk z w) hv

theorem child_accurate (i : Chain (Contact.form t))
    (hB : budget m N ≤ B) (hm : Transferable K B j l r δ η M)
    (hv : Exterior m N j (span R t j i 0) (pin t j i) V) :
    M.Accurate (h.mark (i := i) (Nat.succ_pos _)) (h.children i).read V l r δ η :=
  h.transfer (Nat.succ_pos _) hB hm (h.childBundle i) hv

theorem previous_accurate (hk : k+1 < (Contact.form t).2.2 i+1)
    (hB : budget m N ≤ B) (hm : Transferable K B j l r δ η M)
    (hv : Exterior m N j (span R t j i (k+1)) (pin t j i) V) :
    M.Accurate (h.mark hk) (h.mark (show k < (Contact.form t).2.2 i+1 by omega)) V l r δ η :=
  h.transfer hk hB hm (h.previous hk) hv

end Context

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
