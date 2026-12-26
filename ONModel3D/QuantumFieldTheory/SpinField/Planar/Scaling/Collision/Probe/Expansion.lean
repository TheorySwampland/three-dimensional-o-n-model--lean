module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Expansion.Front
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Base

/-! Expand the single signed dose around the empty stack. The constant
depends only on the fixed budget, windows and number of legs. The
decay at the remote endpoint is retained in the remainder. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Filter
open Collision.Evolution (Budget)
open Collision.Projection (base unit unit_pos)
open Collision.Ring (Stack factor)
open Replica.Free (Legs)
open Replica.Layer (penalty penalty_nonneg)

theorem apply_extra (W : Peak.Windows) (ν : State) (z : UnitFn) (S : Stack)
    (n : ℕ) (P N U V : Legs) :
    apply W n (extra ν z S n P N) U V =
      W.first.sum n (S.mark ν z n (U ++ P) (V ++ N)) := by
  simp only [apply, mark, extra, Stack.mark, Ring.marked, Stack.read, List.cons_append,
    Peak.Windows.first, Ring.window, Ring.Zone.sum, one_mul]

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem expansion {Q : Budget ν z Δ} (W : Peak.Windows) (k : ℕ)
    (hc : factor Δ W.r ≤ Q.C) (hQ : 1 ≤ Q.T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R t : ℝ}, 10 ≤ R → Q.M * |t| ≤ 1/16 →
      ∀ᶠ n : ℕ in atTop, ∀ {P N : Legs}, Ends W R W.r n k P N →
        Difference W n (extra ν z (base W t) n P N) (extra ν z Stack.empty n P N) t
          (C * unit Δ R k * t^2) := by
  let d := 2*(k+2)+1
  let C := penalty d Q.T * Q.M^2 * (32 ^ (d+d) * height W Δ)
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro R t hr ht
  have hR : 0 < R := by linarith only [hr]
  have hV : ∀ v ∈ ({W.r, R} : Finset ℝ), 0 < v := by simp [W.pos, hR]
  have hp : (Stack.empty.push W.r W.first t).Valid Δ Q.C Q.M Q.T Q.η :=
    (Projection.base_fits (Q := Q) W.pos hr hc hQ ht).strong.toPlan
  filter_upwards [base_screen W hr Δ t k, hp.step Q.regular Q.grid Q.capacity hV]
    with n hs he P N hends U V ho
  have hw := hs hends
  obtain ⟨hu,hv⟩ := ho.lengths hends
  rw [apply_extra]
  refine (he (toll_range W R n) (ho.front hw) hu hv).trans ?_
  refine (mul_le_mul_of_nonneg_left (ho.mass_le hends hR hw)
    (mul_nonneg (penalty_nonneg d Q.total) (sq_nonneg _))).trans ?_
  refine le_trans (b := C * unit Δ R k * t^2) ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right 1 C) (unit_pos Δ hR k).le) (sq_nonneg _))
  rw [mul_pow, sq_abs]
  unfold C d
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
