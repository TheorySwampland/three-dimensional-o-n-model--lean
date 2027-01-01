module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Demand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Build the conditional comparison from the actual reporting channel.
The exterior may have arbitrary private noise. -/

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

open Stress.Fixed.Construction.Mesh.Root
open Layout (cell inner outer hub reach origin depth)

variable [Nonempty A]

def Exterior (m N j d : ℕ) (p : Site) (Q : Kernel (↥S → A) J) :=
  ∀ y z, (∀ i : ↥S, i.val ∉ outer m (j^N) d p → y i = z i) → Q.prob y = Q.prob z

theorem opening (hc : Meet.Mixing.Interior K) (h : Placed m N j d p) (hB : budget m N ≤ B)
    {P : Kernel (↥(box (Survey.extentBox m j)) → A) I} {V : Kernel (↥(box (Survey.extentBox m j)) → A) J}
    (v : Bundle K j (j * cost N j) ↑(inner m (j^N) d p) P) (hv : Exterior m N j d p V) :
    Opening K B j (depth m (j^N) d) (Layout.reach m (j^N) d) (Layout.origin m (j^N) d p)
      (h.within hc) P V := by
  have hp := h.positive
  have hb : j ≤ B*j := Nat.le_mul_of_pos_left _ (by unfold budget at hB; omega)
  obtain ⟨ha,hd,hr,hu,hs⟩ := h.parameters hB
  have g := annular hc h
  have hsep : Disjoint (↑(outer m (j^N) d p) \ ↑(inner m (j^N) d p) : Set Site)
      ↑(inner m (j^N) d p) := Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2 h₂
  refine ⟨hs,ha,hd,hr,hu,⟨P.privateLaw,V.privateLaw,?_,?_⟩,⟨j,hb,?_⟩,⟨j,hb,?_⟩⟩
  · intro y z hy
    apply v.reads
    intro i hi
    exact hy i (mem_box_norm.mpr ((Block.mem_move_box _ _ _).mp hi))
  · intro y z hy
    refine hv y z (fun i hi => hy i (fun he => hi ?_))
    exact (Block.mem_move_box _ _ _).mpr (mem_box_norm.mp he)
  · exact g.bundle.sensed.widen (cost_le hB h.large)
  exact (g.bundle.join v hsep).sensed.widen
    ((Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hp) _).trans (paired hB h.large))

theorem accurate (hc : Meet.Mixing.Interior K) (h : Placed m N j d p) (hB : budget m N ≤ B)
    {P : Kernel (↥(box (Survey.extentBox m j)) → A) I} {V : Kernel (↥(box (Survey.extentBox m j)) → A) J}
    (v : Bundle K j (j * cost N j) ↑(inner m (j^N) d p) P) (hv : Exterior m N j d p V)
    {r δ η : ℝ} {M : Model (↥(box (Survey.extentBox m j)) → A)} (hm : Transferable K B j k r δ η M) :
    M.Accurate (sample K (Layout.report m (j^N) d p) (h.within hc)) P V k r δ η :=
  hm (opening hc h hB v hv)

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
