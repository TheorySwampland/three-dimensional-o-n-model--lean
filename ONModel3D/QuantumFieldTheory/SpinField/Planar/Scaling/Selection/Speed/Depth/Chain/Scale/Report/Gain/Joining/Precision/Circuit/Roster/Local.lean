module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Central
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Ledger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Rule

/-! Identify every active kernel with the actual row of its own packet, without sampling unused fine letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster

open Finset Acceleration Turn
open Draw (Mark Marked output)
open Register (Packet Geometry lattice)
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Calibration.Parent (Length address)
open Letter.Period.Magnetic.Report (zone tile)
open Letter.Period.Magnetic.Packing (Grid)
open scoped Classical

variable {m a : ℕ} {H r u δ t : ℝ} {V W U A M Z B X Y : Finset Site}
    {D S T : Finset (Finset Site)} {p q : Marked}
    {x y z : Site} {i : Grid m} {J : Finset (Grid m)}
open Calibration.Parent (Central)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Raise (laws kernel marked)

variable {C : Type} [Fintype C] (pad : C)
    (P L : Site → Word C m → Law C) (a : Words C A) (d : Words C U)

def get (x : Site) := if h : x ∈ U then d ⟨x,h⟩ else pad

def word (m : ℕ) (y : Site) : Word C m := fun i => get pad d (address y i)

def pay (y : Site) := (P y (word pad d m y)).mass (get pad a y)

omit [Fintype C] in
theorem get_mem (hx : x ∈ U) : get pad d x = d ⟨x,hx⟩ := dite_eq_left hx

omit [Fintype C] in
theorem word_sub (hX : X ⊆ U) (h : coreSites J Y ⊆ X)
    (hy : y ∈ Y) (hi : i ∈ J) :
    word pad d m y i = word pad (pull hX d) m y i := by
  have hx : address y i ∈ X := h (mem_biUnion.mpr ⟨_,hy,mem_image.mpr ⟨_,hi,rfl⟩⟩)
  rw [word,word,get_mem pad d (hX hx),get_mem pad _ hx]
  rfl

theorem pay_sub (hX : X ⊆ U) (h : coreSites J Y ⊆ X) (hy : y ∈ Y)
    (hc : Central J (P y)) :
    pay pad P a d y = pay pad P a (pull hX d) y := by
  rw [pay,pay,hc _ (word pad (pull hX d) m y) (fun _ hi => word_sub pad d hX h hy hi)]

variable (hD : Packet H D)
    (hX : Register.support D ∪ Raise.children J Y D ⊆ U)

include hX in
omit [Fintype C] in
theorem kernel_word (hy : y ∈ Y) (hi : i ∈ J) :
    word pad d m y i = Raise.word hD pad (record hD (pull hX d)) y i := by
  obtain ⟨hx,he⟩ := record_word_core hD pad (pull hX d) hy hi
  exact (get_mem pad d (hX hx)).trans he.symm

theorem kernel_row (Z : Finset Site) (hY : Y ⊆ A)
    (hP : ∀ y ∈ A, Central J (P y)) (hL : ∀ y ∈ A, Central J (L y)) :
    Regroup.active (pay pad P a d) (pay pad L a d) Y Z =
      kernel (marked Y Z)
        (laws J pad P Y hD (record hD (pull hX d)))
        (laws J pad L Y hD (record hD (pull hX d))) (pull hY a) := by
  unfold pay
  rw [Regroup.activated (fun y => P y (word pad d m y))
    (fun y => L y (word pad d m y)) (get pad a)]
  have hw (j : ↥Y) (i : Grid m) (hi : i ∈ J) := kernel_word pad d hD hX j.property hi
  have hp : (fun j : ↥Y => P j.val (word pad d m j.val)) =
      laws J pad P Y hD (record hD (pull hX d)) :=
    funext fun j => hP _ (hY j.property) _ _ (hw j)
  have hl : (fun j : ↥Y => L j.val (word pad d m j.val)) =
      laws J pad L Y hD (record hD (pull hX d)) :=
    funext fun j => hL _ (hY j.property) _ _ (hw j)
  rw [hp,hl]
  exact congrArg (kernel _ _ _) (funext fun j => get_mem pad a (hY j.property))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster
end
