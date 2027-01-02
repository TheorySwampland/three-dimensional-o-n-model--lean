module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Mute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Sheet

/-! Split off one unread letter and replace its slot while all other inputs remain fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne update_eq_self)
open Calibration
open Support (Space Fiber Layout)
open Register (Packet lattice)
open Board (RoomFor)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v r w s H δ : ℝ} {B U X Y Z : Finset Site}
    {D : Finset (Finset Site)} {m n : ℕ} (g : Cluster.Scheme F u r H δ m n)
    (l : Parent.Length F u r δ) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1100000
open Roster (Words pull)
open Letter.Period.Magnetic.Report (vacuum)
variable {C : Type} {E : Finset Site} {i : Site}
    {S : Finset Port}
    (z : Input F u v r B) (W : C → Slot.Mass F u)

def peel (hi : i ∉ E) (C : Type) : Words C (insert i E) ≃ C × Words C E where
  toFun x := (x ⟨i,mem_insert_self _ _⟩,Roster.pull (subset_insert _ _) x)
  invFun y j := if h : j.val = i then y.1 else y.2 ⟨_,(mem_insert.mp j.property).resolve_left h⟩
  left_inv x := by
    funext j
    dsimp only
    by_cases h : j.val = i
    · rw [dite_eq_left h]
      exact congrArg x (Subtype.ext h.symm)
    rw [dite_eq_right h]
    rfl
  right_inv y := by
    refine Prod.ext (dite_eq_left rfl) ?_
    funext j
    exact dite_eq_right (fun h : j.val = i => hi (h ▸ j.property))

def changeLetter (i : Site) (a : Slot.Mass F u) : Input F u v r B :=
  update z (.letter i) a

theorem change_here (i : Site) (a : Slot.Mass F u) :
    changeLetter z i a (.letter i) = a := update_self ..

theorem change_away {j : Port} (h : j ≠ Port.letter i) (a : Slot.Mass F u) :
    changeLetter z i a j = z j := update_of_ne h _ _

theorem change_off (hi : Port.letter i ∉ S) (a : Slot.Mass F u) :
    silenced η S (changeLetter z i a) = changeLetter (silenced η S z) i a :=
  reset_update hi _ _ _

theorem clear_empty : silenced η ∅ z = z := by
  funext j
  simp [silenced,reset]

def patch (E : Finset Site) (x : Words C E) : Input F u v r B
  | .old => z .old
  | .group X => z (.group X)
  | .letter y => (if h : y ∈ E then W (x ⟨y,h⟩) else z (.letter y) : Slot.Mass F u)

theorem patch_insert (hi : i ∉ E) (a : C) (x : Words C E) :
    patch z W (insert i E) ((peel hi C).symm (a,x)) =
      changeLetter (patch z W E x) i (W a) := by
  funext j
  cases j with
  | old => exact (change_away _ (by simp : Port.old ≠ Port.letter i) _).symm
  | group X => exact (change_away _ (by simp : Port.group X ≠ Port.letter i) _).symm
  | letter y =>
    by_cases hy : y = i
    · subst y
      rw [change_here,patch]
      erw [dite_eq_left (mem_insert_self i E)]
      exact congrArg W (dite_eq_left rfl)
    rw [change_away _ (show Port.letter y ≠ Port.letter i from fun h => hy (Port.letter.inj h)),patch,patch]
    by_cases he : y ∈ E
    · erw [dite_eq_left he,dite_eq_left (mem_insert_of_mem he)]
      exact congrArg W (dite_eq_right hy)
    erw [dite_eq_right he,dite_eq_right (fun h : y ∈ insert i E => (mem_insert.mp h).elim hy he)]

theorem patch_empty (x : Words C ∅) : patch z W ∅ x = z := by
  funext j
  cases j <;> simp [patch]

theorem silenced_insert (E : Finset Site) (i : Site) :
    silenced η ((insert i E).image Port.letter) z =
      changeLetter (silenced η (E.image Port.letter) z) i (vacuum F u η) := by
  funext j
  by_cases he : j = Port.letter i
  · subst j
    rw [change_here,silenced,reset,ite_eq_left (mem_image_of_mem _ (mem_insert_self _ _))]
    rfl
  simp only [silenced,reset,image_insert,mem_insert,he,false_or,change_away _ he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
