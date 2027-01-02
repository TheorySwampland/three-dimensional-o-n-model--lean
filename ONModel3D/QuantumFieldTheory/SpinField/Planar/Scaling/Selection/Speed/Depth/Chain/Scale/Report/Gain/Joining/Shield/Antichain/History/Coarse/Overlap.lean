module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Volume
import Mathlib.Tactic.Linarith

/-! Bound overlap against an already present neighboring cube. Traversing a finite set linked to the origin only pays for its new strips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Coarse

open Finset
open Critical (mem_box_norm)
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Decay.Product (card_box)
open Stress.Fixed.Construction.Mesh.Root.Block
  (width index tile center tile_near index_mem tile_dist mem_move_box tile_disjoint mem_tile)
open Acceleration.Register (Geometry Packet size)
open Turn.Draw (Marked output)
open Join (Linked)
open scoped Classical

variable {H r u δ : ℝ} {m R : ℕ}
    {S T V U X Y : Finset Site} {x y : Site}
local notation "W" => (width m : ℝ)
set_option maxHeartbeats 850000

theorem strip_inside (g : Geometry m H r u δ) (hy : y ∈ V) (h : ‖x-y‖ ≤ H) :
    StatisticalMechanics.move x (box (2*m-⌈H⌉₊)) ⊆ StatisticalMechanics.move x (box (2*m)) ∩ thick m V := by
  have h₀ := Nat.le_ceil H
  have hv : W = 2*(m:ℝ)+1 := by simp [width]
  have hm : ⌈H⌉₊ ≤ 2*m := Nat.ceil_le.mpr (by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hv,g.one,g.wide])
  intro z hz
  rw [mem_move_box] at hz
  refine mem_inter.mpr ⟨(mem_move_box ..).mpr
    (hz.trans (Nat.cast_le.mpr (Nat.sub_le ..))),mem_biUnion.mpr ⟨y,hy,?_⟩⟩
  rw [mem_move_box]
  rw [Nat.cast_sub hm] at hz
  exact (norm_sub_le_norm_sub_add_norm_sub z x y).trans
    ((add_le_add hz (h.trans h₀)).trans_eq (sub_add_cancel ..))

theorem thick_add (g : Geometry m H r u δ) (hy : y ∈ V) (h : ‖x-y‖ ≤ H) :
    ((thick m (insert x V)).card:ℝ) ≤ (thick m V).card + W^3/2 := by
  have hn : thick m (insert x V) = StatisticalMechanics.move x (box (2*m)) ∪ thick m V := by
    ext z
    simp [thick]
  rw [hn]
  have hi := card_le_card (strip_inside g hy h)
  have he := card_union_add_card_inter (StatisticalMechanics.move x (box (2*m))) (thick m V)
  have hu := congrArg (fun n : ℕ => (n:ℝ)) he
  simp only [Nat.cast_add] at hu
  linarith only [(Nat.cast_le (α:=ℝ)).mpr hi,hu,volume_strip g x]

theorem thick_root (m : ℕ) :
    ((thick m {0}).card:ℝ) ≤ 8 * (width m:ℝ)^3 := by
  rw [thick,singleton_biUnion,moved_volume]
  have hh : 2*((2*m:ℕ):ℝ)+1 ≤ 2*(width m:ℝ) := by
    simp only [width,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    linarith
  exact (pow_le_pow_left₀ (by positivity) hh 3).trans_eq (by ring)

theorem thick_bound (g : Geometry m H r u δ) (h : Linked H {0} V) :
    ((thick m V).card:ℝ) ≤ 8*W^3 + V.card*(W^3/2) := by
  have hV : thick m V ⊆ thick m ({0} ∪ V) := by
    intro x hx
    obtain ⟨z,hz,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨z,mem_union_right _ hz,hx⟩
  exact (Nat.cast_le.mpr (card_le_card hV)).trans
    ((h.sweep (fun U => ((thick m U).card:ℝ))
      (fun _ _ _ => thick_add g)).trans (add_le_add_left (thick_root m) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Coarse
end
