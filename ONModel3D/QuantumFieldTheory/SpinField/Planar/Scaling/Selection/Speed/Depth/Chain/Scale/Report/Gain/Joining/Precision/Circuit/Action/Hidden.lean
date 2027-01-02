module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Erase

/-! For a fixed list of visible words, integrating all remaining child letters inserts only the empty configuration. -/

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
open Board (available vacant)
open Translation.Packet (packets mem_packets)
open Roster (Ledger rest)
variable (hB : B ⊆ U) (hd : D ∈ packets H (available H U B))
    (old : Words C B → Space F (r*(1/2+δ)) r B)
    (d : Parent.Entries C F (r*(1/2+δ)) r) (pad : C)
    (he : E ⊆ vacant U B D)
    (x y : Words C U)
    (hy : ∀ i : ↥U, i.val ∉ E → x i = y i)
variable {I : Type} [Fintype I] [DecidableEq I] {b : I → Finset Site}
    (hl : Ledger U b)

local notation "R" => rest U b

def showWord (x : Words C U) (i : I) := Roster.pull (hl.inside i) x

omit [DecidableEq I] in
theorem show_fill (y : ∀ j, Words C (b j)) (v : Words C (R)) :
    showWord hl ((hl.equiv C).symm (v,y)) = y :=
  congrArg Prod.snd ((hl.equiv C).apply_symm_apply (v,y))

omit [DecidableEq I] in
theorem residual_fill (y : ∀ j, Words C (b j)) (v : Words C (R)) :
    Roster.pull sdiff_subset ((hl.equiv C).symm (v,y)) = v :=
  congrArg Prod.fst ((hl.equiv C).apply_symm_apply (v,y))

omit [DecidableEq I] in
theorem show_same (h : showWord hl x = showWord hl y) (i : ↥U)
    (hi : i.val ∉ R) : x i = y i := by
  have hh : ∃ j, i.val ∈ b j := by
    by_contra he
    exact hi (Roster.mem_rest.mpr ⟨i.property,not_exists.mp he⟩)
  obtain ⟨j,hj⟩ := hh
  exact congrFun (congrFun h j) ⟨_,hj⟩

variable [Fintype C] {T : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ}
    (ht : Tested T) (hr : rest U b ⊆ vacant U B D)
    (hw : ∑ a, W a = vacuum F u η)

omit [DecidableEq I] in
include ht hr hw in
theorem hidden (y : ∀ j, Words C (b j)) :
    (∑ v : Words C (R), T (Board.board g l η hB hd old d W ((hl.equiv C).symm (v,y)))) =
      T (sheet g l η hB hd (silenced η ((R).image Port.letter)
        (data hB old d W ((hl.equiv C).symm ((fun _ => pad),y)) pad))) := by
  refine Eq.trans ?_ (refund η _ W (sheet_slots g l η hB hd) ht (unused_slots hr) hw)
  refine sum_congr rfl fun v _ => ?_
  let z := (hl.equiv C).symm ((fun _ => pad),y)
  have he : showWord hl ((hl.equiv C).symm (v,y)) = showWord hl z :=
    (show_fill hl y v).trans (show_fill hl y _).symm
  rw [patch_data g l η W hB hd old d pad hr _ z (show_same _ z hl he)]
  have hx : Roster.pull (hr.trans sdiff_subset) ((hl.equiv C).symm (v,y)) = v :=
    residual_fill hl y v
  rw [hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
