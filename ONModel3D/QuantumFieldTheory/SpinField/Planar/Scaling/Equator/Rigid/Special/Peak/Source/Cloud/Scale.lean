module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Each integration point receives a wall proportional to its
nearest-neighbor spacing capped at one. The inverse powers of
these radii have exactly the form measured by the collision bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

variable {n : ℕ} {x : Config 2 n} {i j : Fin n}

def step (x : Config 2 n) (i j : Fin n) := if i = j then 1 else min 1 (dist (x i) (x j))

def near (x : Config 2 n) (i : Fin n) :=
  (Finset.univ.image (step x i)).min' ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

theorem near_at (x : Config 2 n) (i : Fin n) : ∃ j, near x i = step x i j := by
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Finset.univ.image (step x i)) ⟨_, Finset.mem_image_of_mem _
      (Finset.mem_univ i)⟩)
  exact ⟨j, hj.symm⟩

theorem near_pos (hx : Function.Injective x) (i : Fin n) : 0 < near x i := by
  obtain ⟨j, hj⟩ := near_at x i
  rw [hj, step]
  split
  · exact one_pos
  rename_i h
  exact lt_min one_pos (dist_pos.mpr (hx.ne h))

theorem near_le (x : Config 2 n) (i : Fin n) : near x i ≤ 1 := by
  have h : near x i ≤ step x i i := Finset.min'_le _ _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  simpa only [step, ite_true] using h

theorem near_dist (x : Config 2 n) (h : i ≠ j) : near x i ≤ dist (x i) (x j) := by
  have hi : near x i ≤ step x i j := Finset.min'_le _ _
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  rw [step, ite_eq_right h] at hi
  exact hi.trans (min_le_right ..)

theorem near_charge (β : ℝ) (a b : Point 2) (x : Config 2 n) (i : Fin n) :
    charge β a b x i (near x i ^ (-β)) := by
  obtain ⟨j, hj⟩ := near_at x i
  rw [hj, step]
  by_cases h : i = j
  · rw [ite_eq_left h, Real.one_rpow]
    exact .inl (weight_one ..)
  rw [ite_eq_right h]
  rcases le_total 1 (dist (x i) (x j)) with ht|ht
  · rw [min_eq_left ht, Real.one_rpow]
    exact .inl (weight_one ..)
  rw [min_eq_right ht, dist_eq_norm]
  exact .inr (.inr ⟨j, Ne.symm h, le_max_right ..⟩)

theorem overlap (hx : Function.Injective x) (h : i ≠ j) :
    10 * (near x i / 128 + near x j / 128) < dist (x i) (x j) := by
  have hp := near_dist x h.symm
  rw [dist_comm] at hp
  linarith only [near_dist x h, hp, dist_pos.mpr (hx.ne h)]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
