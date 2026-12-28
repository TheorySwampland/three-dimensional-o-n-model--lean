module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Block.Turn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Repeated balanced pulses have the required physical geometry.
In particular the slow intervals are located using the true net
bend on each constituent run, shoulders included. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail

open UniqueCFT.Geometry.Pulse (Rails)
open UniqueCFT.Entropy.Pulse Filter

namespace Cycle

variable {T ε η m : ℝ} {k : ℕ} {b c : ℝ → ℝ} {i : Rails 2 (T * k)}

theorem repeated (s : Cycle T ε k) (a : Coordinates i η m b c)
    (hb : ∀ p, |b p| ≤ T ∧ |c p| ≤ T ^ 2)
    (hl : ∀ j : Fin k, b (early T j) = (1 - ε) * T / 4)
    (hr : ∀ j : Fin k, b (late T j) = -((1 - ε) * T / 4)) :
    Nonempty (Repeated i T ε η m) := by
  obtain ⟨t, ht⟩ := a
  have align (p : ℝ) : Aligned i (p + b p) (p - b p) := by
    rw [Aligned, (ht p).2.2.1, (ht p).2.2.2]
    ring
  have hleft (j : Fin k) : Aligned i (left T ε j) (start T j + width T ε) := by
    have he := align (early T j)
    rw [hl j] at he
    rw [show left T ε j = early T j + (1 - ε) * T / 4 by unfold left early width; ring,
      show start T j + width T ε = early T j - (1 - ε) * T / 4 by unfold early width; ring]
    exact he
  have hright (j : Fin k) : Aligned i (right T ε j) (finish T j - width T ε) := by
    have he := align (late T j)
    rw [hr j] at he
    rw [show right T ε j = late T j + -((1 - ε) * T / 4) by unfold right late width; ring,
      show finish T j - width T ε = late T j - -((1 - ε) * T / 4) by
        unfold finish late width; ring]
    exact he
  have hs (p : ℝ) : b p ^ 2 ≤ T ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb p).1 2
  refine ⟨t, s.top, s.bottom, ?_, ?_, ?_, ?_,
    fun _ hd _ _ _ hy hx hy' => s.far t hleft hright hd hy hx hy'⟩
  · intro p
    rw [(ht p).1, add_sub_cancel_left]
    exact (hb p).1
  · intro p
    rw [(ht p).2.1, sub_right_comm, sub_self, zero_sub, abs_neg]
    exact (hb p).1
  · intro x
    obtain ⟨p, rfl⟩ := t.top.coord.surjective x
    rw [(ht p).1, (ht p).2.2.1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg (b p))]
    linarith only [(hb p).2, hs p, sq_nonneg T]
  · intro x
    obtain ⟨p, rfl⟩ := t.bottom.coord.surjective x
    rw [(ht p).2.1, (ht p).2.2.2, sub_right_comm, add_sub_cancel_left]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg (b p))]
    linarith only [(hb p).2, hs p, sq_nonneg T]

end Cycle

theorem block_geometry {h ε : ℝ} (s : Speed 1 h (ε / 4) (1 - margin ε))
    (hε : 0 < ε) (he : ε < 1 / 4) : BlockGeometry s := by
  intro n hn _ hT
  filter_upwards [eventually_gt_atTop 0] with k hk
  have f : Cycle (4 * h * n) ε k := ⟨two_pos.trans_le hT, hε, he, hk⟩
  exact f.repeated (Cycle.coordinates s he hε n k) (Cycle.displacement s hn hk)
    (fun j => Cycle.bend_early s he n j.isLt) (fun j => Cycle.bend_late s he n j.isLt)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail
