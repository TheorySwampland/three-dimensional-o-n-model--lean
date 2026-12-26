module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Scale

/-! The uniform probe dose gives two magnetic spin factors at each
sampled site. Its support is the entire second window, so both the
near pair and separated triple sums use the original cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Collision.Ring (Stack spinUnit)
open Collision.Projection (probeSites)
open Replica
open Replica.Free (Legs)

theorem dose_nonneg (W : Peak.Windows) (z : UnitFn) (n : ℕ) : 0 ≤ dose W z n := by
  intro i
  rw [dose, Finsupp.zero_apply, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) ((Cloud.cube_prob n W.g W.r).1 i)

theorem dose_support (W : Peak.Windows) (z : UnitFn) (n : ℕ) :
    (dose W z n).support = probeSites W n := by
  change _ = Ring.cube n W.g W.r
  rw [← Cloud.cube_support]
  have hp := Ring.spinUnit_pos z n
  have hn : 2 * spinUnit z n ^ 2 ≠ 0 := by positivity
  ext i
  rw [dose, Finsupp.mem_support_iff, Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul,
    mul_ne_zero_iff, and_iff_right hn]

theorem dose_apply (W : Peak.Windows) (z : UnitFn) (n : ℕ) {i : Site} (hi : i ∈ probeSites W n) :
    dose W z n i = 2 * spinUnit z n ^ 2 * ((probeSites W n).card : ℝ)⁻¹ := by
  change i ∈ Ring.cube n W.g W.r at hi
  rw [dose, Finsupp.smul_apply, smul_eq_mul, Cloud.cube_apply, ite_eq_left hi]
  rfl

private theorem near_eq (W : Peak.Windows) (z : UnitFn) (n : ℕ) (η : ℝ) :
    Free.near (dose W z n) (near W n η) = near W n η := by
  rw [Free.near, dose_support]
  exact Finset.inter_eq_right.mpr (Finset.filter_subset _ _)

private theorem far_eq (W : Peak.Windows) (z : UnitFn) (n : ℕ) (η : ℝ) :
    Free.far (dose W z n) (near W n η) = far W n η := by
  rw [Free.far, dose_support]
  rfl

variable (W : Peak.Windows) (ν : State) (z : UnitFn) (S : Stack) (n : ℕ) (P N : Legs)

theorem extra_read :
    read W n (extra ν z S n P N) = spinUnit z n ^ (P.length + N.length) *
      Layer.measure ν (S.field z n) Finset.univ P N (Free.probe (dose W z n)) := by
  have hs : Ring.cube n W.g W.r = probeSites W n := rfl
  rw [read, Ring.avg, hs, Layer.measure, Free.insert_probe, dose_support]
  simp only [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [extra_mark, Layer.measure, dose_apply W z n hi, pow_add]
  ring

theorem extra_price (η K u : ℝ) :
    u * price W n (Ring.link ν z n) η K (extra ν z S n P N) =
      spinUnit z n ^ (P.length + N.length) * Layer.measure ν (S.field z n) Finset.univ P N
        (Free.cost (Free.edge ν) (dose W z n) (near W n η) K u) := by
  classical
  rw [price, Layer.measure, Free.insert_cost, near_eq, far_eq]
  simp only [mul_add, add_div, Finset.sum_div, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun ij hij => ?_)
    (Finset.sum_congr rfl fun a ha => ?_)
  · obtain ⟨hi,hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hij).1
    rw [extra_pair, Layer.measure, dose_apply W z n hi, dose_apply W z n hj, pow_add]
    ring
  · obtain ⟨hi,hjk⟩ := Finset.mem_product.mp (Finset.mem_filter.mp ha).1
    obtain ⟨hj,hk⟩ := Finset.mem_product.mp hjk
    rw [extra_triple, Layer.measure, dose_apply W z n hi, dose_apply W z n hj,
      dose_apply W z n hk, pow_add]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
