module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger.Route

/-! Pay all ancestors of the chosen tasks. For a
local renewal, charge only the records outside the parent's book.
For an outer path, the common horizon may grow with its length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger

open Finset
open Shield.Tree (Balls Grid shrink family forest InBox Child Far Density Short Spaced Along)
open Sweep (Witness State)
open scoped Classical

variable {T E U : Type} [MetricSpace E] [DecidableEq U] {B : Balls T E}
    {G : Grid E} {w : Witness T} {z y : E} {r D M : ℝ} {m n : ℕ}

namespace Stamp

variable (H : Stamp E U)

def due (D : ℝ) := H.localCost D + 2*H.fee

variable [Fintype T] {L : List E} {A : Finset U} {s : State T} {S : Finset T}

theorem branches (hd : Density B m M D) (hR : (256:ℝ)^(2*m+1) ≤ H.ratio)
    (hr : 0 < r) (hs : Spaced r L) (hw : w ∈ forest G B m n r L) :
    extra (H.book B w.high) (H.heads L r) ≤ H.localCost D * w.tips := by
  induction L generalizing w with
  | nil =>
    rw [forest,mem_singleton] at hw
    simp [hw,book,extra]
  | cons z l ih =>
    rw [forest] at hw
    obtain ⟨u,hu,v,hv,rfl⟩ := Tree.mem_join.mp hw
    have he : H.book B (Tree.merge u v).high = H.book B u.high ∪ H.book B v.high :=
      union_biUnion
    rw [Tree.merge_tips (Tree.forest_disjoint hs hr hu hv).1,Nat.mul_add,he,H.heads_cons]
    refine (extra_union _ _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (extra_mono (Finset.Subset.refl _) subset_union_left).trans ?_
      exact (Nat.le_add_right _ _).trans (H.tree hd hR hu hr)
    exact (extra_mono (Finset.Subset.refl _) subset_union_right).trans
      (ih (List.pairwise_cons.mp hs).2 hv)

theorem local_extra (hd : Density B m M D) (hR : (256:ℝ)^(2*m+1) ≤ H.ratio)
    (hr : 0 < r) (ha : Along G B s m n r w) (hs : S ⊆ w.high) (hk : S.card = w.tips)
    (hw : ∀ i, s i = .first ∨ Sweep.exposed (s i) → ∀ y, dist y (B.center i) ≤ r →
      extra (H.stem y r) A ≤ H.fee) :
    extra (H.book B S) A ≤ H.due D * S.card := by
  obtain ⟨L,_,hl,hf,hp⟩ := ha
  have h₀ := H.branches hd hR hr hl hf
  have h₁ : extra (H.heads L r) A ≤ H.fee * L.length := by
    refine H.fixed ?_
    intro z hz
    obtain ⟨i,hi,hx⟩ := hp z hz
    exact hw i hi z hx
  rw [hk,due,Nat.add_mul]
  refine (extra_mono (biUnion_subset_biUnion_of_subset_left _ hs)
    (Finset.Subset.refl _)).trans ((extra_triangle _ (H.heads L r) _).trans
    (Nat.add_le_add h₀ (h₁.trans ?_)))
  exact Nat.mul_le_mul (by omega) (Tree.forest_tips hf hr hl)

theorem full (hd : Density B m M D) (hR : (256:ℝ)^(2*m+1) ≤ H.ratio)
    (hr : 0 < r) (ha : Along G B s m n r w) (hs : S ⊆ w.high) (hk : S.card = w.tips)
    (ht : H.horizon ≤ H.ratio * (S.card*r)) :
    (H.book B S).card ≤ H.due D * S.card := by
  obtain ⟨L,hh,hl,hf,_⟩ := ha
  have h₀ := H.branches hd hR hr hl hf
  have h₁ : extra (H.heads L r) ∅ ≤ 2*H.fee*S.card := by
    refine H.path hr hh (by rw [hk]; exact Tree.forest_tips hf hr hl) ?_
    intro z hz
    rw [extra,sdiff_empty]
    have hp : 0 < S.card := by
      rw [hk]
      exact lt_of_lt_of_le (List.length_pos_of_mem hz) (Tree.forest_tips hf hr hl)
    exact H.shallow _ _ (mul_pos (by exact_mod_cast hp) hr) ht
  rw [extra,sdiff_empty] at h₁
  rw [due,Nat.add_mul]
  refine (extra_cover _ (H.heads L r)).trans (Nat.add_le_add ?_ h₁)
  rw [hk]
  exact (extra_mono (biUnion_subset_biUnion_of_subset_left _ hs) (Finset.Subset.refl _)).trans h₀

end Stamp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger
end
