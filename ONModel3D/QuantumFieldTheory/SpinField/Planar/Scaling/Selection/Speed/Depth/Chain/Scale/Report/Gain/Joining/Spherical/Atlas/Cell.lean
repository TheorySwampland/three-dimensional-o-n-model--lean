module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Interval
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Each index names one of eight facets and three midpoint indices
on that facet. Its radial projection lies on the unit sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical


abbrev Cell (n : ℕ) := Fin 4 × Bool × (Fin 3 → Fin (2*n))

def count (n : ℕ) := 8 * (2*n)^3

variable {n : ℕ}

theorem cell_card (n : ℕ) : Fintype.card (Cell n) = count n := by
  simp [Cell,count]
  ring

def number (n : ℕ) : Fin (count n) ≃ Cell n :=
  (Fintype.equivFinOfCardEq (cell_card n)).symm

namespace Cell

def pivot (u : Cell n) : Space :=
  toLp 2 (Fin.insertNth (α := fun _ : Fin 4 => ℝ) u.1 (if u.2.1 then 1 else -1)
    (fun i => tick (u.2.2 i)))

def center (u : Cell n) : Space := ‖pivot u‖⁻¹ • pivot u

theorem fixed (u : Cell n) :
    pivot u u.1 = if u.2.1 then 1 else -1 :=
  by simp [pivot]

theorem free (u : Cell n) (i : Fin 3) : pivot u (u.1.succAbove i) = tick (u.2.2 i) :=
  by simp [pivot]

theorem fixed_abs (u : Cell n) : |pivot u u.1| = 1 := by
  rw [fixed]
  split <;> simp

theorem free_le (u : Cell n) {i : Fin 4} (hi : i ≠ u.1) :
    |pivot u i| ≤ 1 - gap n := by
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
  rw [free]
  exact tick_abs _

theorem bound (u : Cell n) (i : Fin 4) : |pivot u i| ≤ 1 := by
  by_cases h : i = u.1
  · rw [h,fixed_abs]
  have hn : 0 < n := by have := (u.2.2 0).isLt; omega
  exact (free_le u h).trans (sub_le_self _ (gap_pos hn).le)

theorem component_ne (u : Cell n) (i : Fin 4) : pivot u i ≠ 0 := by
  by_cases h : i = u.1
  · rw [h,fixed]
    split <;> norm_num
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
  rw [free]
  exact tick_ne _

theorem lower (u : Cell n) : 1 ≤ ‖pivot u‖ := by
  rw [← fixed_abs u]
  exact PiLp.norm_apply_le (pivot u) u.1

theorem pivot_pos (u : Cell n) : 0 < ‖pivot u‖ := zero_lt_one.trans_le (lower u)

theorem center_norm (u : Cell n) : ‖center u‖ = 1 := by
  rw [center,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (pivot_pos _).ne']

theorem restore (u : Cell n) : ‖pivot u‖ • center u = pivot u :=
  smul_inv_smul₀ (pivot_pos u).ne' _

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
