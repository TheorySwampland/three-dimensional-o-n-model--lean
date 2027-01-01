module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Annulus.Bridge

/-! Both thin experiments open onto the very same external ring. The original and raised observations retain their exact channels on the common bottom box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

set_option maxHeartbeats 1200000

open Critical Filter Finset Real Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Survey (extentBox thickness shell Index stop ring)
open Layout (budget diameter inner outer)
open Expense (Position pointKernel)
open Recovery.Layer.Band.Tree (extent combine)
open Selection.Return.Local.Digit.Hole (ancestor)
open Meet.Erase (inputs)
open scoped Classical Topology

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m g j d t H : ℕ} {K : Channel (width m) A}
    {p u x : Site} {a a' : Signal.Mark} {ρ : Spacing}
    {P : Kernel (↥(box (extentBox m j)) → A) I}
    {V : Kernel (↥(box (extentBox m j)) → A) J}
local notation "S" => box (extentBox m j)
local notation "B" => budget m 1
local notation "c" => Entry.cost 1 j
local notation "D" => (inner m j d p : Set Site)


open Annulus (position_of_placed fine_fit coarse_fit center_inside)

variable [Nonempty A]
    {w w' : List Signal.Mark}

theorem raised (h : Expense.Record K g j w) (h' : Expense.Record K g (j+1) w')
    (i : Index w) (i' : Index w')
    (z : Layout.Placed m 1 (j+1) (diameter ρ (w'.get i')) (w'.get i').1)
    (hg : 128 ≤ (g:ℝ)*ρ.val)
    (hoff : ‖(w'.get i').1-width m • (w.get i).1‖ ≤ 2*(width m:ℝ))
    (hl : width m*(w.get i).2.1 ≤ (w'.get i').2.1) :
    Raised K g j ρ (w.get i) (w'.get i') := by
  have hp := position_of_placed z
  have hc := h.interior
  have hs := Annulus.letter (a := w.get i) hc hp hoff
  have hv := coarse_fit h h' i i' hp hg hoff hl
  refine ⟨hp,hs,(fine_fit h' i' hp hg).point hc (center_inside m g (thickness 4 (j+1)) (w'.get i')),?_⟩
  refine hv.sample hc (r := (0,{(w.get i).1}))
    ⟨hs.depth,hs.card,hs.within,?_⟩
  intro y hy
  rw [Finset.mem_coe,Annulus.raised_mem,Annulus.parent (a := w.get i) hc hy]
  exact center_inside m g (thickness 4 j) (w.get i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
