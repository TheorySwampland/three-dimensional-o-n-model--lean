module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Rate
public import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Discounted estimates on a finite interval, with zero extension
at both ends and explicit neighboring layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green

open Asymptotics Real Filter Finset
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] {γ A B : ℝ} {n : ℕ} {z : ℤ → H}

def discount (γ : ℝ) (i : ℤ) := exp (γ * i.natAbs)

theorem discount_pos (γ : ℝ) (i : ℤ) : 0 < discount γ i := exp_pos _

theorem discount_one (hγ : 0 ≤ γ) (i : ℤ) : 1 ≤ discount γ i :=
  Real.one_le_exp_iff.mpr (mul_nonneg hγ (Nat.cast_nonneg _))

theorem discount_near (hγ : 0 ≤ γ) {i j : ℤ} (h : j.natAbs ≤ i.natAbs + 1) :
    discount γ j ≤ exp γ * discount γ i := by
  rw [discount, discount, ← Real.exp_add, Real.exp_le_exp]
  have hi : (j.natAbs:ℝ) ≤ i.natAbs + 1 := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_left hi hγ]

def trim (n : ℕ) (z : ℤ → H) (i : ℤ) := if i.natAbs ≤ n then z i else 0

/-- Maximum of the discounted norm, attained on the finite segment. -/
theorem peak (n : ℕ) (z : ℤ → H) (γ : ℝ) :
    ∃ A ≥ (0:ℝ), (∀ i, ‖trim n z i‖ ≤ A * discount γ i) ∧
      ∃ i, ‖trim n z i‖ = A * discount γ i := by
  let S := Icc (-(n:ℤ)) (n:ℤ)
  have hs (i : ℤ) : i ∈ S ↔ i.natAbs ≤ n := by unfold S; rw [mem_Icc]; omega
  obtain ⟨i,hi,hm⟩ := exists_max_image S (fun j => ‖trim n z j‖ / discount γ j)
    ⟨0,(hs _).mpr (by simp)⟩
  have hp := div_nonneg (norm_nonneg (trim n z i)) (discount_pos γ i).le
  refine ⟨_, hp, fun j => ?_, i, (div_mul_cancel₀ _ (discount_pos γ i).ne').symm⟩
  by_cases hj : j ∈ S
  · exact (div_le_iff₀ (discount_pos γ j)).mp (hm j hj)
  rw [trim, ite_eq_right (mt (hs j).mpr hj), norm_zero]
  exact mul_nonneg hp (discount_pos _ _).le

/-- A row takes the old, current and next states. This permits
forward and backward equations to use the same normed space. -/
def neighbors (z : ℤ → H) (i : ℤ) : H × H × H := (z (i-1),z i,z (i+1))

theorem neighbors_bound {i : ℤ} (h : ∀ j : ℤ, j.natAbs ≤ i.natAbs+1 → ‖z j‖ ≤ B) :
    ‖neighbors z i‖ ≤ B := by
  simp only [neighbors, Prod.norm_def, max_le_iff]
  exact ⟨h _ (by omega), h _ (by omega), h _ (by omega)⟩

theorem neighbors_growth (hγ : 0 ≤ γ) (hA : 0 ≤ A)
    (h : ∀ j, ‖z j‖ ≤ A * discount γ j) (i : ℤ) :
    ‖neighbors z i‖ ≤ A * (exp γ * discount γ i) :=
  neighbors_bound fun j hj => (h j).trans
    (mul_le_mul_of_nonneg_left (discount_near hγ hj) hA)

theorem neighbors_trim (hB : 0 ≤ B) (hz : ∀ j : ℤ, j.natAbs ≤ n → ‖z j‖ ≤ B) (i : ℤ) :
    ‖neighbors (trim n z) i‖ ≤ B := by
  refine neighbors_bound fun j _ => ?_
  rw [trim]
  split
  · exact hz _ ‹_›
  · rwa [norm_zero]

theorem trim_inside {i : ℤ} (hi : i.natAbs < n) :
    neighbors (trim n z) i = neighbors z i := by
  have he (j : ℤ) (hj : j.natAbs ≤ i.natAbs+1) : trim n z j = z j :=
    ite_eq_left (hj.trans hi)
  rw [neighbors, neighbors, he (i-1) (by omega), he i (by omega), he (i+1) (by omega)]

theorem trim_outside {i : ℤ} (hi : n+1 < i.natAbs) : neighbors (trim n z) i = 0 := by
  have he (j : ℤ) (hj : n < j.natAbs) : trim n z j = 0 :=
    ite_eq_right (not_le.mpr hj)
  rw [neighbors, he (i-1) (by omega), he i (by omega), he (i+1) (by omega)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green
