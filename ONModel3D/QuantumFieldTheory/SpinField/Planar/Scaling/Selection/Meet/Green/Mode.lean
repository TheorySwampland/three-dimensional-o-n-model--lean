module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Local
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An explicit Green row for a two-way difference equation with
stable, unstable and pinned center directions, allowing singular
forward and backward coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green

open Asymptotics Real Filter Finset
open scoped Topology

variable {H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L R : H →L[ℝ] G} {P : H →L[ℝ] X} {ρ K : ℝ}

/-- The fixed two-way equation R z(j+1) - L z(j). Neither of its
coefficients is required to be invertible. -/
def equation (L R : H →L[ℝ] G) (_i : ℤ) : H × H × H →L[ℝ] G :=
  ((R.comp (ContinuousLinearMap.snd ℝ H H) -
    L.comp (ContinuousLinearMap.fst ℝ H H)).comp (ContinuousLinearMap.snd ℝ H (H × H)))

theorem equation_apply (L R : H →L[ℝ] G) (z : ℤ → H) (i : ℤ) :
    equation L R i (neighbors z i) = R (z (i+1)) - L (z i) := rfl

/-- Stable and unstable propagators on the source space, and a
neutral mode pinned at the origin. The identities are only one-step
relations between the specified linear maps. -/
structure Mode (L R : H →L[ℝ] G) (P : H →L[ℝ] X) (ρ K : ℝ) where
  stable : ℕ → G →L[ℝ] H
  unstable : ℕ → G →L[ℝ] H
  neutral : G →L[ℝ] H
  anchor : X →L[ℝ] H
  split : ∀ x, stable 0 (R x) + unstable 0 (L x) + anchor (P x) = x
  forward : ∀ k x, stable (k+1) (R x) = stable k (L x)
  backward : ∀ k x, unstable (k+1) (L x) = unstable k (R x)
  right : ∀ x, neutral (R x) = anchor (P x)
  left : ∀ x, neutral (L x) = anchor (P x)
  stable_bound : ∀ k, ‖stable k‖ ≤ K * exp (-ρ * k)
  unstable_bound : ∀ k, ‖unstable k‖ ≤ K * exp (-ρ * k)
  neutral_bound : ‖neutral‖ ≤ K
  anchor_bound : ‖anchor‖ ≤ K

namespace Mode

variable (M : Mode L R P ρ K)

/-- The negative sign in the backward term accounts for solving
against the left coefficient of the equation. -/
def past (i j : ℤ) := if j < i then M.stable (i-j-1).toNat else 0
def future (i j : ℤ) := if i ≤ j then -M.unstable (j-i).toNat else 0
def pinned (i j : ℤ) :=
  if 0 ≤ j ∧ j < i then M.neutral else if i ≤ j ∧ j < 0 then -M.neutral else 0
def row (i j : ℤ) := M.past i j + M.future i j + M.pinned i j

theorem past_difference (i j : ℤ) (x : H) :
    M.past i (j-1) (R x) - M.past i j (L x) =
      if i = j then M.stable 0 (R x) else 0 := by
  rcases lt_trichotomy j i with h | h | h
  · rw [past,past, ite_eq_left (by omega : j-1 < i), ite_eq_left h, ite_eq_right h.ne',
      show (i-(j-1)-1).toNat = (i-j-1).toNat+1 by omega, M.forward, sub_self]
  · subst j
    simp only [past, ite_eq_left (by omega : i-1 < i), lt_self_iff_false, ite_false,
      _root_.zero_apply, sub_zero, ite_true, show (i-(i-1)-1).toNat = 0 by omega]
  · simp only [past, ite_eq_right (by omega : ¬j-1 < i), ite_eq_right (not_lt.mpr h.le),
      _root_.zero_apply, sub_self, ite_eq_right h.ne]

theorem future_difference (i j : ℤ) (x : H) :
    M.future i (j-1) (R x) - M.future i j (L x) =
      if i = j then M.unstable 0 (L x) else 0 := by
  rcases lt_trichotomy j i with h | h | h
  · simp only [future, ite_eq_right (by omega : ¬ i ≤ j-1), ite_eq_right (not_le.mpr h),
      _root_.zero_apply, sub_self, ite_eq_right h.ne']
  · subst j
    simp only [future, ite_eq_right (by omega : ¬ i ≤ i-1), le_refl, ite_true,
      _root_.zero_apply, zero_sub, _root_.neg_apply, neg_neg, sub_self, Int.toNat_zero]
  · rw [future,future,ite_eq_left (by omega : i ≤ j-1), ite_eq_left h.le,
      ite_eq_right h.ne, _root_.neg_apply, _root_.neg_apply,
      show (j-i).toNat = (j-1-i).toNat+1 by omega, M.backward, sub_self]

theorem pinned_difference (i j : ℤ) (x : H) :
    M.pinned i (j-1) (R x) - M.pinned i j (L x) =
      (if i = j then M.anchor (P x) else 0) - if j = 0 then M.anchor (P x) else 0 := by
  unfold pinned
  split_ifs <;> first | omega | simp only [_root_.zero_apply, _root_.neg_apply,
    M.left, M.right, sub_self, sub_zero, zero_sub, neg_neg]

theorem difference (i j : ℤ) (x : H) :
    M.anchor (P (isolated j x 0)) + (M.row i (j-1) (R x) - M.row i j (L x)) =
      isolated j x i := by
  simp only [row, _root_.add_apply]
  rw [add_sub_add_comm, add_sub_add_comm, M.past_difference, M.future_difference,
    M.pinned_difference, isolated, isolated]
  by_cases he : i = j
  · simp only [ite_eq_left he]
    have ht : (if 0 = j then x else 0) = if j = 0 then x else 0 := by
      split_ifs <;> first | rfl | omega
    rw [ht]
    split
    · exact (show _ = M.stable 0 (R x) + M.unstable 0 (L x) + M.anchor (P x) by abel).trans
        (M.split x)
    · rw [map_zero, map_zero, zero_add, sub_zero, M.split]
  · simp only [ite_eq_right he, zero_add, zero_sub]
    by_cases hu : 0 = j
    · rw [ite_eq_left hu, ite_eq_left hu.symm, add_neg_cancel]
    rw [ite_eq_right hu, ite_eq_right (Ne.symm hu), map_zero, map_zero, neg_zero, add_zero]

end Mode

def modeCost (ρ K : ℝ) := K * exp ρ + K

theorem modeCost_ge (ρ : ℝ) (hk : 0 ≤ K) : K ≤ modeCost ρ K :=
  le_add_of_nonneg_left (mul_nonneg hk (exp_pos _).le)

namespace Mode

variable (M : Mode L R P ρ K)

theorem past_bound (hK : 0 ≤ K) (i j : ℤ) :
    ‖M.past i j‖ ≤ K * exp ρ * exp (-ρ * (j-i).natAbs) := by
  unfold past
  split
  · next h =>
    refine (M.stable_bound _).trans_eq ?_
    have ht : ((i-j-1).toNat : ℝ) + 1 = (j-i).natAbs := by
      exact_mod_cast (show (i-j-1).toNat + 1 = (j-i).natAbs by omega)
    rw [← ht, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · rw [norm_zero]
    positivity

theorem future_bound (hK : 0 ≤ K) (i j : ℤ) :
    ‖M.future i j‖ ≤ K * exp (-ρ * (j-i).natAbs) := by
  unfold future
  split
  · next h =>
    rw [norm_neg, show (j-i).toNat = (j-i).natAbs by omega]
    exact M.unstable_bound _
  · rw [norm_zero]
    positivity

theorem pinned_bound (hK : 0 ≤ K) (i j : ℤ) :
    ‖M.pinned i j‖ ≤ modeCost ρ K * (if j.natAbs ≤ i.natAbs then (1:ℝ) else 0) := by
  have hb := M.neutral_bound.trans (modeCost_ge ρ hK)
  by_cases h : j.natAbs ≤ i.natAbs
  · rw [ite_eq_left h,mul_one]
    unfold pinned
    split
    · exact hb
    split
    · rw [norm_neg]; exact hb
    · rw [norm_zero]; exact hK.trans (modeCost_ge _ hK)
  rw [pinned, ite_eq_right (by omega : ¬ (0 ≤ j ∧ j < i)),
    ite_eq_right (by omega : ¬ (i ≤ j ∧ j < 0)), norm_zero, ite_eq_right h, mul_zero]

theorem row_bound (hK : 0 ≤ K) (i j : ℤ) :
    ‖M.row i j‖ ≤ modeCost ρ K *
      (exp (-ρ * (j-i).natAbs) + (if j.natAbs ≤ i.natAbs then 1 else 0)) := by
  rw [row, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ (M.pinned_bound hK i j))
  rw [modeCost,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (M.past_bound hK i j) (M.future_bound hK i j))

theorem impulse (i j : ℤ) (x : H) :
    ∑ k ∈ Icc (j-1) (j+1), M.row i k (equation L R k (neighbors (isolated j x) k)) =
      M.row i (j-1) (R x) - M.row i j (L x) := by
  have hs : Icc (j-1) (j+1) = ({j-1,j,j+1} : Finset ℤ) := by
    ext k
    simp only [mem_Icc, mem_insert, mem_singleton]
    omega
  rw [hs, sum_insert (by simp only [mem_insert, mem_singleton]; omega),
    sum_insert (by simp only [mem_singleton]; omega), sum_singleton]
  simp only [equation_apply, isolated, sub_add_cancel, ite_true,
    ite_eq_right (by omega : j-1 ≠ j), ite_eq_right (by omega : j+1 ≠ j),
    ite_eq_right (by omega : j+1+1 ≠ j), map_zero, sub_zero, zero_sub, map_neg, add_zero]
  exact (sub_eq_add_neg _ _).symm

def response (hK : 0 ≤ K) : Local (equation L R) P ρ (modeCost ρ K) where
  center _ := M.anchor
  row := M.row
  anchor _ := M.anchor_bound.trans (modeCost_ge ρ hK)
  entry := M.row_bound hK
  impulse i j x := by rw [M.impulse, M.difference]

end Mode

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green
