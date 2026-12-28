module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Patch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Decay of the curvature between a small cube and a distant wall

Decompose the wall into a fixed number of smaller boxes, retaining the
patch with the largest cross response. The constants do not depend on
the field strength or the size of the two boxes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory Filter NonGaussian
open scoped Topology

open Angle Real

variable {R t b : ℕ} {C : ℝ}

theorem far_wall {y : Site} (hR : 2 ≤ R) (hy : y ∈ cubeWall R) :
    (R : ℝ) / 2 ≤ dist (0 : Site) y := by
  have h₁ : ((R - 1 : ℕ) : ℝ) < ‖y‖ :=
    lt_of_not_ge fun h => (Finset.mem_sdiff.mp hy).2 (Critical.mem_box_norm.mpr h)
  rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one] at h₁
  have h₂ : (2 : ℝ) ≤ R := by exact_mod_cast hR
  rw [dist_zero_left]
  linarith

private theorem sizes (ht : 1 ≤ t) (hb : 1000 ≤ b) :
    200 ≤ b * t ∧ 80 * (4 * t + 1) ≤ b * t := by
  have h := Nat.mul_le_mul_right t hb
  omega

private theorem separated (ht : 1 ≤ t) (hb : 1000 ≤ b) {y : Site}
    (hy : y ∈ cubeWall (b * t)) :
    40 * max ((4 * t + 1 : ℕ) : ℝ) ((b * t / 200 : ℕ) : ℝ) ≤ dist (0 : Site) y := by
  obtain ⟨hu, hv⟩ := sizes ht hb
  refine le_trans ?_ (far_wall (by omega) hy)
  rw [le_div_iff₀ zero_lt_two, mul_right_comm, ← Nat.cast_max]
  norm_num
  exact_mod_cast (show 80 * max (4 * t + 1) (b * t / 200) ≤ b * t by omega)

private theorem small_ratio (hC : 0 < C) (ht : 1 ≤ t) (hb : 1000 ≤ b) {y : Site}
    (hy : y ∈ cubeWall (b * t)) :
    C * √(((4 * t + 1 : ℕ) : ℝ) * ((b * t / 200 : ℕ) : ℝ)) / dist (0 : Site) y ≤
      2 * C / √(b : ℝ) := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hu := (sizes ht hb).1
  have hy' := far_wall (by omega) hy
  rw [Nat.cast_mul] at hy'
  have hd : 0 < dist (0 : Site) y := lt_of_lt_of_le (by positivity) hy'
  have hs : ((4 * t + 1 : ℕ) : ℝ) ≤ 5 * t := by exact_mod_cast (by omega : 4 * t + 1 ≤ 5 * t)
  have hr : 5 * ((b * t / 200 : ℕ) : ℝ) ≤ b * (t : ℝ) := by
    exact_mod_cast (by omega : 5 * (b * t / 200) ≤ b * t)
  have hm : ((4 * t + 1 : ℕ) : ℝ) * ((b * t / 200 : ℕ) : ℝ) ≤ b * (t : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ ((b * t / 200 : ℕ) : ℝ))).trans
      (by linarith only [mul_le_mul_of_nonneg_left hr ht'.le])
  have hsqrt := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_mul hb'.le, Real.sqrt_sq ht'.le] at hsqrt
  rw [div_le_div_iff₀ hd (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hC.le)
    (Real.sqrt_nonneg _)).trans ?_
  calc
    _ = 2 * C * ((b : ℝ) * t / 2) := by
      rw [show C * (√(b : ℝ) * t) * √(b : ℝ) = C * (√(b : ℝ)) ^ 2 * t by ring,
        Real.sq_sqrt hb'.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hy' (by positivity)

theorem JointBound.uniform (h : JointBound C) (hC : 0 < C)
    (ht : 1 ≤ t) (hb : 1000 ≤ b) (hsmall : 2 * C / √(b : ℝ) ≤ 1 / 8) :
    UniformCross (box (4 * (b * t))) (box (4 * t + 1)) (cubeWall (b * t))
      ((((2 * 200 + 1 : ℕ) ^ 3 : ℕ) : ℝ) * 4 * (2 * C) / √(b : ℝ)) := by
  intro w hw
  let R := b * t
  let D := box (4 * R)
  let S := box (4 * t + 1)
  have hR : 200 ≤ R := (sizes ht hb).1
  have hv : 80 * (4 * t + 1) ≤ R := (sizes ht hb).2
  have hbox (x : Site) (hx : x ∈ cubeWall R) : x - 0 ∈ box (200 * (R / 200 + 1)) := by
    rw [sub_zero]
    exact box_le_box (by omega : R ≤ 200 * (R / 200 + 1)) (Finset.mem_sdiff.mp hx).1
  obtain ⟨A, y, hA, hy, hclose, hpatch⟩ :=
    exists_patch 0 (wall_nonempty (by omega : 1 ≤ R)) hbox D S w hw
  have hy' := hA hy
  have hSD : S ⊆ D := box_le_box (by omega)
  have hAD : A ⊆ D := hA.trans (Finset.sdiff_subset.trans (box_le_box (by omega)))
  have hS : S ⊆ move 0 (box (4 * t + 1)) := fun x hx => by
    simpa using (mem_move 0 x).mpr hx
  have hY : A ⊆ move y (box (R / 200)) := fun x hx => by
    simpa using (mem_move y (x - y)).mpr (hclose x hx)
  have hmoment := h w hw.le _ _ _ hSD hAD 0 y _ (R / 200) (by omega) (by omega)
    hS hY (separated ht hb hy')
  have hratio := small_ratio hC ht hb hy'
  have hm := cross_le_of_joint hSD hAD hw.le (hratio.trans hsmall) hmoment
  refine hpatch.trans ((mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 4)))
    (Nat.cast_nonneg _)).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole
end
