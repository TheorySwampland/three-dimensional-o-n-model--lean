module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Record

/-! Separate the arriving activity words from the retained and ordinary letters at their original fine positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival

open Finset Acceleration Calibration Turn
open Register (Packet)
open Cluster (site)
open Translation.Packet (packets mem_packets)
open Board (available vacant touches rests)
open Roster (Words)
open Raise (Touched Record)
open scoped Classical

variable {C : Type} {H : ℝ} {U B X : Finset Site} {D : Finset (Finset Site)}
    (hB : B ⊆ U) (hd : D ∈ packets H (available H U B)) (pad : C)

local notation "D₀" => And.right (mem_packets.mp hd)
local notation "V₀" => vacant U B D
set_option maxHeartbeats 1100000

theorem apart : Disjoint (Register.support D) (vacant U B D) :=
  disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 (mem_union_right _ h₁)

def divide : Words C U ≃ Words C B × Record C D₀ V₀ where
  toFun x := (Roster.pull hB x,touches hd x,rests B D x)
  invFun y i := if e : i.val ∈ B then y.1 ⟨i.val,e⟩ else Raise.lookup D₀ pad y.2 i.val
  left_inv x := by
    funext i
    dsimp only
    by_cases e : i.val ∈ B
    · rw [dite_eq_left e]; rfl
    rw [dite_eq_right e]
    by_cases ha : i.val ∈ Register.support D
    · obtain ⟨Y,hY,hi⟩ := Register.mem_support.mp ha
      obtain ⟨j,hj⟩ := (D₀).enumerate.surjective ⟨Y,hY⟩
      have ht : i.val ∈ site D₀ j := by rw [site,hj]; exact hi
      rw [Raise.lookup_occupied _ _ _ apart j ht]
      rfl
    have hv : i.val ∈ V₀ := mem_sdiff.mpr ⟨i.property,fun h => (mem_union.mp h).elim e ha⟩
    rw [Raise.lookup_idle _ _ _ hv]
    unfold rests
    exact congrArg x (Subtype.ext (congrArg (fun y : ↥(V₀) => y.val)
      ((V₀).equivFin.symm_apply_apply ⟨i.val,hv⟩)))
  right_inv y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      exact dite_eq_left i.property
    · funext i z
      have hs := Register.subset_support ((D₀).enumerate i).property z.property
      have hn : z.val ∉ B := fun h => Board.active_away hd _ h _ hs ((Register.lattice H).self _)
      dsimp only [touches]
      rw [dite_eq_right hn]
      exact Raise.lookup_occupied D₀ pad _ apart i z.property
    funext j
    have ht := ((V₀).equivFin.symm j).property
    have hn : ((V₀).equivFin.symm j).val ∉ B :=
      fun h => (mem_sdiff.mp ht).2 (mem_union_left _ h)
    dsimp only [rests]
    rw [dite_eq_right hn,Raise.lookup_idle _ _ _ ht]
    exact congrArg y.2.2 ((V₀).equivFin.apply_symm_apply j)

theorem divide_symm (z : Words C B) (x : Touched C D₀) (a : Fin (V₀).card → C) :
    let y := (divide hB hd pad).symm (z,x,a)
    Roster.pull hB y = z ∧ touches hd y = x ∧ rests B D y = a := by
  have he := (divide hB hd pad).apply_symm_apply (z,x,a)
  exact ⟨congrArg Prod.fst he,congrArg (fun p => p.2.1) he,congrArg (fun p => p.2.2) he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival
end
