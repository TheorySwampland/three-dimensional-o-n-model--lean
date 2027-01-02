module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Read

/-! Sum the complete top word by its retained letters and its untouched complement. The reindexing uses the actual layout order of the ordinary letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open Exterior (Reading Separation)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y Z : Finset Site} {O : Family}

set_option maxHeartbeats 900000
open Register (lattice Packet)
open Translation.Packet (packets mem_packets)
open Translation.Vacuum (distant)
open Parent (Length Entries)
open Cluster (Scheme)
variable {H δ : ℝ} {m n : ℕ} {A : Type} [Fintype A]
    {D : Finset (Finset Site)} {U B : Finset Site}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)

local notation "v₀" => r*(1/2+δ)

open Roster (Words pull)
open Raise (Touched)


theorem mem_unoccupied {z : Site} :
    z ∈ vacant U B ∅ ↔ z ∈ U ∧ z ∉ B := by
  simp [vacant,Register.support]

def cut (hB : B ⊆ U) (A : Type) :
    Words A U ≃ Words A B × (Fin (vacant U B ∅).card → A) where
  toFun x := (pull hB x,rests B ∅ x)
  invFun y i := if he : i.val ∈ B then y.1 ⟨i.val,he⟩ else
    y.2 ((vacant U B ∅).equivFin ⟨i.val,mem_unoccupied.mpr ⟨i.property,he⟩⟩)
  left_inv x := by
    funext i
    dsimp only
    split
    · rfl
    · unfold rests
      apply congrArg x
      rename_i hn
      let j : ↥(vacant U B ∅) := ⟨i.val,mem_unoccupied.mpr ⟨i.property,hn⟩⟩
      have he := congrArg (fun z : ↥(vacant U B ∅) => z.val)
        ((vacant U B ∅).equivFin.symm_apply_apply j)
      exact Subtype.ext he
  right_inv y := by
    apply Prod.ext
    · funext i
      dsimp only [Roster.pull]
      rw [dite_eq_left i.property]
    funext i
    dsimp only [rests]
    have hn := (mem_unoccupied.mp ((vacant U B ∅).equivFin.symm i).property).2
    rw [dite_eq_right hn]
    exact congrArg y.2 ((vacant U B ∅).equivFin.apply_symm_apply i)

theorem cut_sum (hB : B ⊆ U) (g : Words A B → (Fin (vacant U B ∅).card → A) → ℝ) :
    ∑ x : Words A U, g (pull hB x) (rests B ∅ x) = ∑ z, ∑ y, g z y := by
  have he := Fintype.sum_equiv (cut hB A)
    (fun x => g (pull hB x) (rests B ∅ x)) (fun p => g p.1 p.2) (fun _ => rfl)
  exact he.trans (Fintype.sum_prod_type _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
