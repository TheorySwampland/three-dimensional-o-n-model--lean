module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Parent
import Mathlib.Tactic.Linarith

/-! Enlarge the initial observed support to a finite set linked to the origin. A bounded number of linked sites fits in one fixed measurement window. -/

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

theorem box_neighbor (h : x ∈ box (R+1)) :
    ∃ y ∈ box R, ‖x-y‖ ≤ (1:ℝ) := by
  let y : Site := fun i => max (-(R:ℤ)) (min R (x i))
  refine ⟨y, (Pressure.box_mem_iff ..).mpr ?_,?_⟩
  · intro i
    dsimp only [y]
    omega
  have hh : x-y ∈ box 1 := by
    rw [Pressure.box_mem_iff]
    intro i
    have hx := (Pressure.box_mem_iff ..).mp h i
    simp only [Pi.sub_apply,y]
    omega
  simpa using mem_box_norm.mp hh

theorem linked_box (hH : 1 ≤ H) (R : ℕ) : Linked H {0} (box R) := by
  induction R with
  | zero =>
    intro U hu hn
    obtain ⟨x,hx⟩ := hn
    refine ⟨x,hx,0,mem_union_left _ (mem_singleton_self _),?_⟩
    rw [sub_zero]
    exact (mem_box_norm.mp (hu hx)).trans (by simpa using zero_le_one.trans hH)
  | succ R ih =>
    intro U hu hn
    have hs : box R ⊆ box (R+1) := fun _ h =>
      mem_box_norm.mpr ((mem_box_norm.mp h).trans (Nat.cast_le.mpr (Nat.le_succ R)))
    by_cases h : (U ∩ box R).Nonempty
    · obtain ⟨x,hx,y,hy,hxy⟩ := ih _ inter_subset_right h
      refine ⟨x,(mem_inter.mp hx).1,y,?_,hxy⟩
      rcases mem_union.mp hy with hy|hy
      · exact mem_union_left _ hy
      obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
      exact mem_union_right _ (mem_sdiff.mpr ⟨hs hy,fun h => hy' (mem_inter.mpr ⟨h,hy⟩)⟩)
    obtain ⟨x,hx⟩ := hn
    obtain ⟨y,hy,hxy⟩ := box_neighbor (hu hx)
    exact ⟨x,hx,y,mem_union_right _ (mem_sdiff.mpr
      ⟨hs hy,fun h' => h ⟨y,mem_inter.mpr ⟨h',hy⟩⟩⟩),hxy.trans hH⟩

theorem linked_radius (hH : 0 ≤ H) (h : Linked H S V) {a : ℝ}
    (ha : ∀ z ∈ S, ‖z‖ ≤ a) :
    ∀ z ∈ V, ‖z‖ ≤ a + V.card * H := by
  induction V using Finset.strongInductionOn generalizing S a with
  | _ V ih =>
    intro z hz
    obtain ⟨x,hx,y,hy,he⟩ := h V Subset.rfl ⟨z,hz⟩
    simp at hy
    have h₀ : ‖x‖ ≤ a+H := by
      linarith only [ha y hy,he,norm_sub_norm_le x y]
    have h₁ : ∀ z ∈ insert x S, ‖z‖ ≤ a+H := by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact h₀
      exact (ha _ hz).trans (le_add_of_nonneg_right hH)
    by_cases e : z = x
    · rw [e]
      exact h₀.trans (add_le_add_right (le_mul_of_one_le_left hH
        (by exact_mod_cast (show 1 ≤ V.card from card_pos.mpr ⟨x,hx⟩))) _)
    have ht := ih _ (erase_ssubset hx) (h.erase x) h₁ z (mem_erase.mpr ⟨e,hz⟩)
    have he' : (V.card:ℝ) = (V.erase x).card + 1 := by
      exact_mod_cast (card_erase_add_one hx).symm
    rw [he']
    linarith only [ht]

theorem small_window (hH : 0 ≤ H) (h : Linked H {0} V) (hv : V.card ≤ 52) :
    V ⊆ box ⌈52*H⌉₊ := by
  intro x hx
  have he := linked_radius hH h (a:=0) (by simp) x hx
  rw [zero_add] at he
  exact mem_box_norm.mpr (he.trans ((mul_le_mul_of_nonneg_right
    (show (V.card:ℝ) ≤ 52 by exact_mod_cast hv) hH).trans (Nat.le_ceil _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Coarse
end
