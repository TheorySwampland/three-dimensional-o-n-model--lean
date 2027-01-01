module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Family
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All products and joins below fit a single polynomial cost per layer.
Keep the actual outer and hidden districts as support bounds. -/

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

def cost (N j : ℕ) := j^((N*4+1)*3)

theorem paired (hB : budget m N ≤ B) (hj : 25 * width m ≤ j) :
    j * cost N j + j * cost N j ≤ j^B := by
  have hw := Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
  have hj' : 2 ≤ j := by omega
  unfold budget at hB
  have hb : (N*4+1)*3+2 ≤ B := by omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < j) hb)
  rw [pow_succ,pow_succ]
  unfold cost
  calc
    _ = (j^((N*4+1)*3)*j)*2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hj'

theorem cost_le (hB : budget m N ≤ B) (hj : 25 * width m ≤ j) : cost N j ≤ j^B := by
  have hh := Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
  exact Nat.pow_le_pow_right (by omega : 0 < j) (by unfold budget at hB; omega)

theorem annular (hc : Meet.Mixing.Interior K) (h : Placed m N j d p) :
    Single K j (cost N j) W
      (↑(Layout.outer m (j^N) d p) \ ↑(Layout.inner m (j^N) d p))
      (Layout.report m (j^N) d p) :=
  ⟨h.stop_le,h.card,h.within hc,fun _ hy => Layout.inputs_sides hc hy⟩

theorem presented (hc : Meet.Mixing.Interior K) (h : Placed m N j d p) :
    Single K j (cost N j) W ↑(Layout.outer m (j^N) d p) (Layout.report m (j^N) d p) :=
  (annular hc h).mono Set.sdiff_subset le_rfl

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
