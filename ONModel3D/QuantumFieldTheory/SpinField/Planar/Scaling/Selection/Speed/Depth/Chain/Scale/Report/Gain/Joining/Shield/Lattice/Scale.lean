module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March.Spacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rank a stage and its color within a generation. Linear spacing
instead of exponential interpolation gives the same strict cone
order and leaves room for disjoint fortyfold boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset
open Shield.Tree (Grid Balls Density eligible shrink)
open March (Zone Prior Spacing)
open Frontier (Layout)
open scoped Classical

variable {T : Type} {R : ℝ} {k : ℕ} {i j : T}

structure Mesh (T : Type) (R : ℝ) (k : ℕ) where
  center : T → Space
  side : T → ℝ
  rank : T → ℕ
  large : 1 ≤ R
  positive : ∀ i, 0 < side i
  bound : ∀ i, rank i < k
  gap : ∀ i j, side i < side j → 3*side i ≤ side j
  same : ∀ i j, i ≠ j → side i = side j → rank i = rank j →
    40*R*(side i+side j) < dist (center i) (center j)

namespace Mesh

variable (S : Mesh T R k)

def unit (i : T) := 5000*R*S.side i

def radius (i : T) := (3*(k:ℝ) - S.rank i)*S.unit i

def apart (i j : T) := 40*R*(S.side i+S.side j) < dist (S.center i) (S.center j)

theorem unit_pos (i : T) : 0 < S.unit i :=
  mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le S.large)) (S.positive _)

theorem lower (i : T) : 2*k*S.unit i ≤ S.radius i := by
  refine mul_le_mul_of_nonneg_right ?_ (S.unit_pos i).le
  linarith only [show (S.rank i:ℝ) < k from Nat.cast_lt.mpr (S.bound i)]

theorem upper (i : T) : S.radius i ≤ 3*k*S.unit i :=
  mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) (S.unit_pos i).le

theorem paid (i : T) : S.unit i ≤ S.radius i := by
  have hk : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr ((Nat.succ_pos _).trans_le (S.bound i))
  exact (le_mul_of_one_le_left (S.unit_pos i).le (show 1 ≤ 2*(k:ℝ) by
    linarith only [hk])).trans (S.lower i)

def balls : Balls T Space where
  center := S.center
  radius := S.radius
  positive i := (S.unit_pos i).trans_le (S.paid i)

theorem no_self (i : T) : ¬ S.apart i i := by
  have hr := S.large
  have hs := S.positive i
  unfold apart
  rw [dist_self]
  exact not_lt.mpr (by positivity)

theorem symmetric (ha : S.apart i j) : S.apart j i := by
  rwa [apart,dist_comm,add_comm]

theorem scale_gap (h : S.side j < S.side i) : S.radius j + S.unit i ≤ S.radius i := by
  have hu : 3*S.unit j ≤ S.unit i := by
    unfold unit
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (S.gap _ _ h) (by have := S.large; positivity)
  have hk : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr ((Nat.succ_pos _).trans_le (S.bound i))
  have hu' := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) k)
  have hi := le_mul_of_one_le_left (S.unit_pos i).le hk
  linarith only [S.upper j,S.lower i,hu',hi]

theorem rank_gap (he : S.side j = S.side i) (h : S.rank i < S.rank j) :
    S.radius j + S.unit i ≤ S.radius i := by
  have hu : S.unit j = S.unit i := by rw [unit,unit,he]
  have ht : (S.rank i:ℝ)+1 ≤ S.rank j := by exact_mod_cast Nat.succ_le_of_lt h
  rw [radius,radius,hu]
  linarith only [mul_le_mul_of_nonneg_right ht (S.unit_pos i).le]

theorem prior (h : ¬ S.apart i j) (hd : S.side j ≤ S.side i)
    (hg : S.radius j + S.unit i ≤ S.radius i) : Prior S.balls i j := by
  refine ⟨lt_of_lt_of_le (lt_add_of_pos_right _ (S.unit_pos i)) hg,?_⟩
  change dist (S.center i) (S.center j) ≤ (S.radius i-S.radius j)/30
  have hr : 0 < R := zero_lt_one.trans_le S.large
  have ht := mul_le_mul_of_nonneg_left hd hr.le
  have hu := not_lt.mp h
  unfold unit at hg
  linarith only [ht,hg,hu,mul_pos hr (S.positive i)]

theorem spacing {L : Layout T} (h : ∀ i j, L.apart i j ↔ S.apart i j)
    (Z : Zone S.balls) : Spacing Z L := by
  intro i j _ _ hn hd
  have hi : ¬ S.apart i j := fun he => hd ((h i j).mpr he)
  have hj : ¬ S.apart j i := fun he => hi (S.symmetric he)
  rcases lt_trichotomy (S.side i) (S.side j) with hl|he|hg
  · exact .inr (S.prior hj hl.le (S.scale_gap hl))
  · rcases lt_trichotomy (S.rank i) (S.rank j) with hl|he'|hg
    · exact .inl (S.prior hi he.ge (S.rank_gap he.symm hl))
    · exact (hi (S.same i j hn he he')).elim
    exact .inr (S.prior hj he.le (S.rank_gap he hg))
  exact .inl (S.prior hi hg.le (S.scale_gap hg))

end Mesh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
