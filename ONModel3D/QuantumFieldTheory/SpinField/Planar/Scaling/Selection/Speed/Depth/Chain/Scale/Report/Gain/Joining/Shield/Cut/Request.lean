module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Tables
import Mathlib.Tactic.Positivity

/-! Only finite depths need a comparison by analytic approximation.
The reference level is allowed to move with the list, including
when a singleton straddles the price layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Cut

open Real (exp)

variable {T : Type} {M : Layout T} {I : Finset T} {i : T} {H : ℕ} {c ε δ : ℝ}

inductive Request (M : Layout T) (H : ℕ) (c ε : ℝ) : Finset T → ℝ → Prop
  | batch {j S I} (h : Batch M j S) (sub : I ⊆ S) (front : ∀ i ∈ I, M.level i ≤ M.last)
      (many : S.card ≤ 2*I.card) (pos : S.Nonempty) (small : S.card ≤ H) :
      Request M H c ε I (c*exp S.card)
  | single {i : T} (above : M.level i < M.pivot) (front : M.level i ≤ M.last) :
      Request M H c ε {i} (ε/32)

theorem Request.depth (h : Request M H c ε I δ) (hi : i ∈ I) :
    M.level i ≤ M.pivot + 2*M.width*H := by
  cases h with
  | batch h sub _ _ _ small =>
    exact (M.depth i (sub hi)).trans (Nat.add_le_add h.above
      (h.count.trans (Nat.mul_le_mul_left _ small)))
  | single above _ =>
    rw [mem_singleton.mp hi]
    exact above.le.trans (Nat.le_add_right _ _)

theorem Request.count (h : Request M H c ε I δ) : I.card ≤ H+1 := by
  cases h with
  | batch _ sub _ _ _ small => exact (card_le_card sub).trans (small.trans (Nat.le_succ _))
  | single => simp

theorem Request.nonempty (h : Request M H c ε I δ) : I.Nonempty := by
  cases h with
  | batch _ _ _ many pos _ =>
    have := card_pos.mpr pos
    exact card_pos.mp (by omega)
  | single => exact singleton_nonempty _

theorem Request.front (h : Request M H c ε I δ) (hi : i ∈ I) : M.level i ≤ M.last := by
  cases h with
  | batch _ _ front _ _ _ => exact front _ hi
  | single _ front => rwa [mem_singleton.mp hi]

theorem Request.cost (h : Request M H c ε I δ) (hc : 0 < c) (he : 0 < ε) : 0 < δ := by
  cases h <;> positivity

theorem cutoff (Z V : ℕ) (hc : 0 < c) :
    ∃ H : ℕ, 2*V ≤ H ∧ (3:ℝ)^Z ≤ c * exp H := by
  obtain ⟨h,hh⟩ := exists_nat_gt ((3:ℝ)^Z/c)
  refine ⟨max (2*V) h,le_max_left _ _,(div_le_iff₀' hc).mp ?_⟩
  exact (hh.le.trans (Nat.cast_le.mpr (le_max_right _ _))).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

end Physical.Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
