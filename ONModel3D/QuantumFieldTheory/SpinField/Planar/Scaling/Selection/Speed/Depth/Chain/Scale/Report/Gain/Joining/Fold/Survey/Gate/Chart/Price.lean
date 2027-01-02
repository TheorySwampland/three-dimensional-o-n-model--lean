module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Trailhead
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger.Forest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger.Register
import Mathlib.Tactic.Linarith

/-! Count the physical archive along an alarm path up to a freely chosen cutoff. This reserves half of the global counting budget for the coarser levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset
open Shield.Tree (walks paths roots Short Density forest_tips)
open Ledger (Stamp extra extra_cover extra_mono)
open scoped Classical

variable {T U : Type} [DecidableEq U] [Fintype T]
    {r R M D : ℝ} {z : Space} {B : Shield.Tree.Balls T Space}
    {m n h : ℕ} {w : Sweep.Witness T} {S : Finset T}

local instance (priority := 2000) : DecidableEq Space := fun _ _ => Classical.propDecidable _

private theorem walk_short {x : Space} {L : List Space} (hr : 0 < r)
    (hw : L ∈ walks grid r h x) :
    ∃ l, L = x :: l ∧ Shield.Tree.Short r L := by
  induction h generalizing x L with
  | zero =>
    rw [walks,mem_singleton] at hw
    subst L
    exact ⟨[],rfl,by simp [Shield.Tree.Short]⟩
  | succ h ih =>
    rw [walks] at hw
    obtain ⟨y,hy,hw⟩ := mem_biUnion.mp hw
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hw
    obtain ⟨u,rfl,hu⟩ := ih hl
    exact ⟨_,rfl,List.isChain_cons_cons.mpr
      ⟨(Zoom.net_step hr hy).trans (by linarith),hu⟩⟩

theorem path_price (H : Stamp Space U) (hd : Density B m M D)
    (hR : (256:ℝ)^(2*m+1) ≤ H.ratio) (hr : 0 < r)
    (hw : w ∈ roots grid B m n z R r h) (hs : S ⊆ w.high) (hk : S.card = w.tips)
    (ht : H.horizon ≤ H.ratio*(S.card*r)) :
    (H.book B S).card ≤ H.due D * S.card := by
  obtain ⟨L,hl,hf⟩ := mem_biUnion.mp hw
  obtain ⟨hn,he⟩ := mem_filter.mp hl
  obtain ⟨x,_,hh⟩ := mem_biUnion.mp hn
  have hs' := (walk_short hr hh).choose_spec.2
  have h₀ := H.branches hd hR hr he hf
  have h₁ : extra (H.heads L r) ∅ ≤ 2*H.fee*S.card := by
    refine H.path hr hs' (by rw [hk]; exact forest_tips hf hr he) ?_
    intro y hy
    rw [extra,sdiff_empty]
    have hp : 0 < S.card := by
      rw [hk]
      exact lt_of_lt_of_le (List.length_pos_of_mem hy) (forest_tips hf hr he)
    exact H.shallow _ _ (mul_pos (by exact_mod_cast hp) hr) ht
  rw [extra,sdiff_empty] at h₁
  rw [Stamp.due,Nat.add_mul]
  refine (extra_cover _ (H.heads L r)).trans (Nat.add_le_add ?_ h₁)
  rw [hk]
  exact (extra_mono (biUnion_subset_biUnion_of_subset_left _ hs) (Finset.Subset.refl _)).trans h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
