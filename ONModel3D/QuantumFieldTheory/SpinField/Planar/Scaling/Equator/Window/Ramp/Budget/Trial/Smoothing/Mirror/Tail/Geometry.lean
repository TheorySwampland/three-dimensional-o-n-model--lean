module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Tail.Stage
import Mathlib.Tactic.Positivity

/-! # Arbitrary cube centers and one-color crossing estimates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Tail

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open XY.Current (internalBonds)
open Classical

variable {A U B Λ : Finset Site} {ω : BondState A} {i : Fin 2} {x y : Site}

open Stress.Fixed.Gap.Arm.Tail (Stage)
open Stress.Fixed.Gap
open WallGate WallGate.Angle

variable {s : ℕ} {M : ℝ}

variable {r L k : ℕ} {o : Site}

theorem moved (x o : Site) : x ∈ move o U ↔ x - o ∈ U := by
  rw [← mem_move o (x-o),add_comm o,sub_add_cancel]

theorem inside (h : r ≤ L) : move o (box r) ⊆ move o (box L) :=
  fun x hx => (moved x o).mpr (Band.Bridge.box_mono h ((moved x o).mp hx))

theorem separate (h : r < L) : Disjoint (move o (box r)) (move o (cubeWall L)) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  exact (Finset.mem_sdiff.mp ((moved x o).mp hy)).2
    (Band.Bridge.box_mono (show r ≤ L - 1 by omega) ((moved x o).mp hx))

theorem stay (hr : 1 ≤ L) (hx : x ∈ move o (box L)) (hy : x ∉ move o (cubeWall L))
    (hd : dist x y ≤ 1) : y ∈ move o (box L) := by
  have he : x-o ∈ box (L-1) := by
    by_contra h
    exact hy ((moved x o).mpr (Finset.mem_sdiff.mpr ⟨(moved x o).mp hx,h⟩))
  exact (moved y o).mpr (Band.Bridge.move_box hr he (by rw [dist_sub_right]; exact hd))

theorem small {σ C K : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C)
    (hp : Thin.PowerOne σ C K) (hk : 0 < k) (hK : K ≤ k)
    (hprice : C * ((1:ℝ) / k)^σ ≤ 1 / (4*M^2))
    (hr : 1 ≤ r) (hL : k*r ≤ L) (V Λ : Finset Site) :
    UniformCross Λ (V ∩ move o (box r)) (V ∩ move o (cubeWall L)) (1 / (4*M^2)) := by
  have hkl : (k:ℝ) * r ≤ L := by exact_mod_cast hL
  have hl := (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg r)).trans hkl
  have hL' : 0 < L := (Nat.mul_pos hk hr).trans_le hL
  have hq : (r:ℝ) / L ≤ 1 / k := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact hkl
  have h := hp r L hr hl o Λ (V ∩ move o (box r)) (V ∩ move o (cubeWall L))
    (fun x h => Critical.mem_box_norm.mp ((moved x o).mp (Finset.mem_inter.mp h).2))
    (fun x h => (Thin.wall_norm ((moved x o).mp (Finset.mem_inter.mp h).2)).ge)
  exact fun t ht => (h t ht).trans
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hq hσ.le) hC).trans hprice)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Tail
end
