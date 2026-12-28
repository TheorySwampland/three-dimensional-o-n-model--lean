module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Mirror

/-! # Both grid endpoints share one radius and one cost -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid (Law)
open Displacement
open Displacement renaming central → derivative
open Shell (mirror)
open Stress.Fixed.Construction.Mesh.Grid
open Stress.Fixed.Construction.Mesh renaming sample → measured

variable {ν : Law} {g : ℕ → ℝ} {A C q : ℝ} {k n m : ℕ}

theorem short_bounds (ha : Adjacent g n m) :
    ((radius g n : ℕ) : ℝ) ≤ 256 * m * g m ^ 8 ∧
      m * g m ^ 8 ≤ 2 * (2 * (radius g n : ℝ) + 1) := by
  have hp := ha.fine
  have hu := hp.trans_le ha.decrease
  constructor
  · refine (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)*g n^8)).trans ?_
    refine (mul_le_mul (Nat.cast_le.mpr ha.le)
      (pow_le_pow_left₀ hu.le ha.close 8) (by positivity) (by positivity)).trans_eq ?_
    ring
  have hle : (m:ℝ) ≤ 2*n := by exact_mod_cast ha.twice
  have hh : n * g n ^ 8 < (radius g n : ℝ) + 1 := Nat.lt_floor_add_one _
  refine (mul_le_mul hle (pow_le_pow_left₀ hp.le ha.decrease 8)
    (by positivity) (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh.le.trans
    (by linarith only [Nat.cast_nonneg (α := ℝ) (radius g n)])) zero_le_two

theorem sensor (hν : IsFreeBoundaryState betaChi ν) (W : Window) (H : Marks)
    (hk : 4 ≤ (k:ℝ)) (ha : Adjacent g n m)
    (hA : 0 ≤ A) (hC : 102 ≤ C) (hq : 24 ≤ q) (hℓ : 8 ≤ length g m) (p : Part) :
    Endpoint ν (probe (Net.reading W ν H k) g A p n) (2 * reportRadius g C A m)
      (radius g n) m (g m) (gridCost W k * intensity m (g m) (depth A (g m)) q) := by
  have ht := ha.fine.trans_le ha.decrease
  have hd := depth_one hA ht ha.coarse
  have hi : 1 ≤ C := by linarith only [hC]
  have hr := ha.radius_le hA (zero_le_one.trans hi)
  have hp : 4 ≤ length g n := by linarith only [ha.length_right,hℓ]
  have hw : 0 < reportRadius g C A n :=
    Nat.cast_pos.mp ((by positivity : 0 < length g n).trans_le
      (length_le_radius hd (by positivity) hi))
  have hu := sample_local hν W H hk hp hd hC
  have hv := sample_translates hν W H hk hp hd hC
  exact of_sample hu hv (Nat.cast_pos.mpr (ha.positive.trans_le ha.le)) ha.fine
    (local_price ha hA (Net.bound_pos W hk).le
      (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)) hq)
    (local_price ha hA (entryPrice_pos W hk 2).le
      (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)) hq)
    hr (hw.trans_le hr) ((radius_le hd ht ha.coarse hi).trans hr)
    (short_bounds ha).1 (short_bounds ha).2 p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
