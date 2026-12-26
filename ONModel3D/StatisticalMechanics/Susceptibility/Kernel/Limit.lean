module

public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.State
import ONModel3D.StatisticalMechanics.ExternalField.Limit.Sum

/-! For a fixed field, exponential decay gives summable majorants even after
taking square roots of the transverse kernel and inserting polynomial weights.
This covers both the time windows in slice (6) and the overlap in overlap (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel

open Filter PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (fieldKernel torusKernel)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h : ℝ}

theorem rad_le_length (x : Site) : (rad x : ℝ) ≤ ExternalField.length x := by
  obtain ⟨k, hk⟩ := Decay.Radial.exists_rad x
  rw [← hk, Nat.cast_natAbs, Int.cast_abs]
  exact Finset.single_le_sum (f := fun k => |(x k : ℝ)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ _)

theorem summable_polynomial {r : ℝ} (hr : 0 < r) (d : ℕ) :
    Summable fun x : Site => (1 + (rad x : ℝ)) ^ d * Real.exp (-(r * ExternalField.length x)) := by
  have hp : 0 < r / 2 := half_pos hr
  let C := (d.factorial : ℝ) / (r / 2) ^ d
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_)
    ((ExternalField.Limit.summable_exp_length hp).mul_left (C * Real.exp (r / 2)))
  let t := ExternalField.length x
  have ht : 0 ≤ t := (Nat.cast_nonneg (rad x)).trans (rad_le_length x)
  have h1 : (1 + (rad x : ℝ)) ^ d ≤ C * Real.exp (r / 2 * (1 + t)) := by
    refine (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (rad_le_length x)) d).trans ?_
    have h2 := Real.pow_div_factorial_le_exp (r / 2 * (1 + t)) (by positivity) d
    rw [mul_pow, div_le_iff₀ (by positivity)] at h2
    unfold C
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm, mul_comm (d.factorial : ℝ)]
    exact h2
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  change C * Real.exp (r / 2 * (1 + t) + -(r * t)) = C * Real.exp (r / 2 + -(r / 2 * t))
  ring_nf

theorem sum_limit (_hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h)
    {F : ∀ L : Side, Cube L → ℝ} {f : Site → ℝ} {C : ℝ} {d : ℕ}
    (ht : ∀ x, Tendsto (fun L => F L (project L x)) atTop (𝓝 (f x)))
    (hb : ∀ᶠ L in atTop, ∀ z, |F L z| ≤
      C * (1 + (rad (lift z) : ℝ)) ^ d * Real.sqrt (torusKernel i j β h (project L) z)) :
    Summable f ∧ Tendsto (fun L => ∑ z, F L z) atTop (𝓝 (∑' x, f x)) := by
  obtain ⟨r, hr, he⟩ := torus_decay hij hβ hh
  refine dominated ((summable_polynomial (half_pos hr) d).mul_left
    (|C| * Real.sqrt (2 / h))) (fun _ => by positivity) ht ?_
  filter_upwards [hb] with L hL z
  refine (hL z).trans ?_
  have hs := Real.sqrt_le_sqrt (he L z)
  rw [Real.sqrt_mul (by positivity), ← Real.exp_half,
    show -(r * ExternalField.length (lift z)) / 2 =
      -(r / 2 * ExternalField.length (lift z)) by ring] at hs
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) hs
    (by positivity) (by positivity)) (le_of_eq ?_)
  ring

theorem torus_le_sqrt (hij : i ≠ j) (hβ : 0 ≤ β) (h : ℝ) {L : Side} (z : Cube L) :
    torusKernel i j β h (project L) z ≤ Real.sqrt (torusKernel i j β h (project L) z) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq]
  exact mul_le_of_le_one_right (torus_nonneg hij hβ z) (torus_le_one _ _ _ _ _)

theorem weighted_limit (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h)
    {w : Site → ℝ} {C : ℝ} {d : ℕ} (hw : ∀ x, |w x| ≤ C * (1 + (rad x : ℝ)) ^ d) :
    Summable (fun x => w x * fieldKernel β i j h x) ∧
    Tendsto (fun L : Side => ∑ z, w (lift z) * torusKernel i j β h (project L) z)
      atTop (𝓝 (∑' x, w x * fieldKernel β i j h x)) := by
  refine sum_limit hN hij hβ hh (C := C) (d := d) (fun x => ?_) ?_
  · refine ((tendsto_torus (i := i) (j := j) hN hβ hh x).const_mul (w x)).congr' ?_
    filter_upwards [eventually_lift_project x] with L hL
    rw [hL]
  · refine Eventually.of_forall fun L z => ?_
    rw [abs_mul, abs_of_nonneg (torus_nonneg hij hβ.le z)]
    exact mul_le_mul (hw _) (torus_le_sqrt hij hβ.le h z) (torus_nonneg hij hβ.le z)
      ((abs_nonneg _).trans (hw _))

theorem summable (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) :
    Summable (fieldKernel β i j h) := by
  simpa only [one_mul] using (weighted_limit hN hij hβ hh (w := fun _ => 1)
    (C := 1) (d := 0) (by simp)).1

theorem tendsto_sum (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) :
    Tendsto (fun L : Side => ∑ z, torusKernel i j β h (project L) z)
      atTop (𝓝 (∑' x, fieldKernel β i j h x)) := by
  simpa only [one_mul] using (weighted_limit hN hij hβ hh (w := fun _ => 1)
    (C := 1) (d := 0) (by simp)).2

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel
end
