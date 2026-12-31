module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Grid
import Mathlib.Tactic.Linarith

/-! The forest keeps the actual positions used by an attachment.
Passing to a parent cell does not create an edge. Each edge can
contribute to a telescoping estimate only once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Shield.Lattice (Space)

structure Forest (M : Type) where
  event : Finset M
  pos : M → Space
  birth : M → ℕ
  rank : M → ℕ
  parent : M → M
  earlier : ∀ e ∈ event, birth (parent e) ≤ birth e
  down : ∀ e ∈ event, rank (parent e) < rank e

namespace Forest

variable {M : Type} (F : Forest M)

def past (j : ℕ) := F.event.filter fun e => F.birth e < j

def present (j : ℕ) := F.event.filter fun e => F.birth e = j

def length (e : M) := dist (F.pos e) (F.pos (F.parent e))

def charge (f : M → ℝ) (e : M) := max 0 (f e - f (F.parent e))

def reach (z : Space) (r : ℝ) (e : M) := max 0 (r - dist (F.pos e) z)

theorem telescope (j : ℕ) (f : M → ℝ)
    (h : ∀ e, F.birth e < j → e ∉ F.event → f e ≤ 0)
    (e : M) (he : F.birth e < j) :
    f e ≤ ∑ x ∈ F.past j, F.charge f x := by
  suffices aux : ∀ S : Finset M, ∀ m : M, F.birth m < j →
      (∀ x ∈ F.past j, F.rank x ≤ F.rank m → x ∈ S) →
      f m ≤ ∑ x ∈ S, F.charge f x from aux _ e he (fun _ hx _ => hx)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro m hm hr
    by_cases ha : m ∈ F.event
    · have hs := hr m (mem_filter.mpr ⟨ha,hm⟩) le_rfl
      have hp := ih _ (erase_ssubset hs) (F.parent m) ((F.earlier m ha).trans_lt hm)
        (fun x hx h' => by
          have ht := h'.trans_lt (F.down m ha)
          exact mem_erase.mpr ⟨fun he => (ne_of_lt ht) (congrArg F.rank he),hr x hx ht.le⟩)
      rw [← add_sum_erase _ _ hs]
      exact (sub_le_iff_le_add.mp (le_max_right _ _ : f m - f (F.parent m) ≤ F.charge f m)).trans
        (add_le_add le_rfl hp)
    exact (h m hm ha).trans (sum_nonneg fun x _ => le_max_left _ _)

theorem charge_reach (z : Space) (r : ℝ) (e : M) :
    F.charge (F.reach z r) e ≤
      if dist (F.pos e) z < r then F.length e else 0 := by
  unfold charge reach length
  by_cases h : dist (F.pos e) z < r
  · rw [ite_eq_left h,max_eq_right (sub_nonneg.mpr h.le)]
    refine max_le dist_nonneg ?_
    have ht := dist_triangle_left (F.pos (F.parent e)) z (F.pos e)
    have hx := le_max_right (0:ℝ) (r - dist (F.pos (F.parent e)) z)
    linarith only [ht,hx]
  rw [ite_eq_right h,max_eq_left (sub_nonpos.mpr (not_lt.mp h))]
  exact max_le le_rfl (sub_nonpos.mpr (le_max_left _ _))

theorem visit (z : Space) (r : ℝ) (j : ℕ)
    (hr : ∀ e, F.birth e < j → e ∉ F.event → r ≤ dist (F.pos e) z)
    (e : M) (he : F.birth e < j) (hz : F.pos e = z) :
    r ≤ ∑ x ∈ F.past j, if dist (F.pos x) z < r then F.length x else 0 := by
  have hh (m) (hm : F.birth m < j) (ha : m ∉ F.event) : F.reach z r m ≤ 0 :=
    max_le le_rfl (sub_nonpos.mpr (hr m hm ha))
  refine le_trans ?_ ((F.telescope _ _ hh e he).trans (sum_le_sum fun x _ => F.charge_reach z r x))
  simp only [reach,hz,dist_self,sub_zero,le_max_iff,le_refl,or_true]

end Forest

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
