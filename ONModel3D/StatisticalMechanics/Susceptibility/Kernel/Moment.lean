module

public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Limit
public import ONModel3D.StatisticalMechanics.Susceptibility.Scale.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Level

/-! Passage to the lattice for the fixed windows and tails, second moments,
and the geometric mean of the field and zero-field kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel

open Filter PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (fieldKernel torusKernel)
open Window (level radius)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h : ℝ}

theorem radius_lift {L : Side} (z : Cube L) : radius z = rad (lift z) := rfl

theorem level_lift {L : Side} (z : Cube L) (k : Fin 3) :
    level (z k) = (lift z k).natAbs := rfl

section Limit

variable (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h)

include hN hij hβ hh

theorem tendsto_J (n : ℕ) :
    Tendsto (fun L : Side => ∑ z, Scale.weight n (lift z) * torusKernel i j β h (project L) z)
      atTop (𝓝 (Scale.J n (fieldKernel β i j h))) := by
  refine (weighted_limit hN hij hβ hh (w := Scale.weight n) (C := 1) (d := 0) ?_).2
  intro x
  rw [abs_of_nonneg (Scale.weight_nonneg _ _), pow_zero, one_mul]
  exact Scale.weight_le_one n x

theorem tendsto_tailSq (n : ℕ) :
    Tendsto (fun L : Side => ∑ z : Cube L,
      if n < radius z then torusKernel i j β h (project L) z ^ 2 else 0) atTop
      (𝓝 (Scale.tailSq n (fieldKernel β i j h))) := by
  refine (sum_limit hN hij hβ hh (C := 1) (d := 0)
    (f := fun x => if n < rad x then fieldKernel β i j h x ^ 2 else 0)
    (F := fun L z => if n < radius z then torusKernel i j β h (project L) z ^ 2 else 0)
    (fun x => ?_) ?_).2
  · have ht := (tendsto_torus (i := i) (j := j) hN hβ hh x).pow 2
    by_cases hx : n < rad x
    · rw [ite_eq_left hx]
      refine ht.congr' ?_
      filter_upwards [eventually_lift_project x] with L hL
      rw [radius_lift, hL, ite_eq_left hx]
    · rw [ite_eq_right hx]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lift_project x] with L hL
      rw [radius_lift, hL, ite_eq_right hx]
  · refine Eventually.of_forall fun L z => ?_
    rw [pow_zero, one_mul, one_mul]
    split_ifs
    · rw [abs_of_nonneg (sq_nonneg _), sq]
      exact (mul_le_of_le_one_right (torus_nonneg hij hβ.le z) (torus_le_one _ _ _ _ _)).trans
        (torus_le_sqrt hij hβ.le h z)
    · rw [abs_zero]
      exact Real.sqrt_nonneg _

theorem tendsto_subset (p : Site → Prop) [DecidablePred p] :
    Tendsto (fun L : Side => ∑ z,
      if p (lift z) then torusKernel i j β h (project L) z else 0) atTop
      (𝓝 (∑' x, if p x then fieldKernel β i j h x else 0)) := by
  have hw (x : Site) : |if p x then (1 : ℝ) else 0| ≤ 1 * (1 + (rad x : ℝ)) ^ 0 := by
    split_ifs <;> simp
  simpa only [ite_mul, one_mul, zero_mul] using (weighted_limit hN hij hβ hh
    (w := fun x => if p x then 1 else 0) (C := 1) (d := 0) hw).2

theorem tendsto_tail (r : ℕ) :
    Tendsto (fun L : Side => ∑ z : Cube L,
      if r ≤ radius z then torusKernel i j β h (project L) z else 0) atTop
      (𝓝 (∑' x, if r ≤ rad x then fieldKernel β i j h x else 0)) :=
  tendsto_subset hN hij hβ hh fun x => r ≤ rad x

theorem tendsto_layer (r : ℕ) (k : Fin 3) :
    Tendsto (fun L : Side => ∑ z : Cube L,
      if r ≤ level (z k) then torusKernel i j β h (project L) z else 0) atTop
      (𝓝 (∑' x, if r ≤ (x k).natAbs then fieldKernel β i j h x else 0)) :=
  tendsto_subset hN hij hβ hh fun x => r ≤ (x k).natAbs

theorem tendsto_moment (k : Fin 3) :
    Tendsto (fun L : Side => ∑ z : Cube L,
      (level (z k) : ℝ) ^ 2 * torusKernel i j β h (project L) z) atTop
      (𝓝 (∑' x : Site, (x k : ℝ) ^ 2 * fieldKernel β i j h x)) := by
  have hw (x : Site) : |(x k : ℝ) ^ 2| ≤ 1 * (1 + (rad x : ℝ)) ^ 2 := by
    rw [one_mul, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Decay.Radial.abs_le_rad x k).trans
      (le_add_of_nonneg_left zero_le_one)) _
  refine (weighted_limit hN hij hβ hh (w := fun x => (x k : ℝ) ^ 2)
    (C := 1) (d := 2) hw).2.congr ?_
  intro L
  simp only [level_lift, Nat.cast_natAbs, Int.cast_abs, sq_abs]

theorem radius_limit :
    Summable (fun x => (rad x : ℝ) ^ 2 * fieldKernel β i j h x) ∧
    Tendsto (fun L : Side => ∑ z : Cube L,
      (radius z : ℝ) ^ 2 * torusKernel i j β h (project L) z) atTop
      (𝓝 (∑' x : Site, (rad x : ℝ) ^ 2 * fieldKernel β i j h x)) := by
  refine weighted_limit hN hij hβ hh (w := fun x => (rad x : ℝ) ^ 2) (C := 1) (d := 2) ?_
  intro x
  rw [one_mul, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_left zero_le_one) _

theorem tendsto_radius :
    Tendsto (fun L : Side => ∑ z : Cube L,
      (radius z : ℝ) ^ 2 * torusKernel i j β h (project L) z) atTop
      (𝓝 (∑' x : Site, (rad x : ℝ) ^ 2 * fieldKernel β i j h x)) :=
  (radius_limit hN hij hβ hh).2

theorem sqrt_limit :
    Summable (fun x => Real.sqrt (fieldKernel β i j h x)) ∧
    Tendsto (fun L : Side => ∑ z, Real.sqrt (torusKernel i j β h (project L) z)) atTop
      (𝓝 (∑' x, Real.sqrt (fieldKernel β i j h x))) := by
  refine sum_limit hN hij hβ hh (C := 1) (d := 0)
    (fun x => (tendsto_torus hN hβ hh x).sqrt) (Eventually.of_forall fun _ _ => ?_)
  rw [abs_of_nonneg (Real.sqrt_nonneg _), pow_zero, one_mul, one_mul]

theorem overlap_limit :
    Summable (fun x => Real.sqrt (spinTwoPoint (isotropicState N β) x / N *
      fieldKernel β i j h x)) ∧
    Tendsto (fun L : Side => ∑ z, Real.sqrt (torusKernel i j β 0 (project L) z *
      torusKernel i j β h (project L) z)) atTop
      (𝓝 (∑' x, Real.sqrt (spinTwoPoint (isotropicState N β) x / N *
        fieldKernel β i j h x))) := by
  refine sum_limit hN hij hβ hh (C := 1) (d := 0)
    (fun x => ((tendsto_zero hN hβ x).mul (tendsto_torus hN hβ hh x)).sqrt)
    (Eventually.of_forall fun L z => ?_)
  rw [abs_of_nonneg (Real.sqrt_nonneg _), pow_zero, one_mul, one_mul]
  exact Real.sqrt_le_sqrt (mul_le_of_le_one_left (torus_nonneg hij hβ.le z)
    (torus_le_one _ _ _ _ _))

end Limit

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel
end
