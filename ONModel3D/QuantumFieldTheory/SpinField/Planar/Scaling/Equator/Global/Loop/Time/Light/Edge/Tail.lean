module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Turn
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Tail.Sum
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A summable digit cost and its Euclidean coordinate estimate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter Finset UniqueCFT.Entropy
open scoped Topology
open Equator.Plane (Bit block block_mono)
open Equator.Plane.Weight (factor price)
open Equator.Plane.Tail (quota quota_nonneg remainder small)
open NonGaussian (betaChi)

def toll (i : Bit) : ℝ := 3 * (cost i ^ 3 - 1)

theorem toll_nonneg (i : Bit) : 0 ≤ toll i :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (cost_ge i)))

private theorem exp_sub_one_le (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg x) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, sub_mul, one_mul] at h
  linarith only [h]

private theorem toll_le_price (i : Bit) :
    toll i ≤ ((9/2 : ℝ) * Real.exp (3 * factor betaChi)) * (4 * price betaChi i.2) := by
  let a := factor betaChi * Equator.Plane.Angle.step i.2
  have hf : 0 ≤ factor betaChi := by unfold factor; positivity
  have ha : 0 ≤ a := mul_nonneg hf (Equator.Plane.Angle.step_pos _).le
  have hstep : Equator.Plane.Angle.step i.2 ≤ 1 := by
    rw [Equator.Plane.Angle.step, div_le_one₀ (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hexp : Real.exp (3 * a) ≤ Real.exp (3 * factor betaChi) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hf hstep) (by norm_num))
  have hpow : cost i ^ 3 = Real.exp (3 * a) := by
    change Real.exp a ^ 3 = _
    exact (Real.exp_natCast_mul 3 a).symm
  calc
    toll i = 3 * (Real.exp (3 * a) - 1) := by rw [toll, hpow]
    _ ≤ 3 * (3 * a * Real.exp (3 * a)) :=
      mul_le_mul_of_nonneg_left (exp_sub_one_le (3 * a)) (by norm_num)
    _ ≤ 3 * (3 * a * Real.exp (3 * factor betaChi)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexp (mul_nonneg (by norm_num) ha)) (by norm_num)
    _ = _ := by
      change _ = ((9/2 : ℝ) * Real.exp (3 * factor betaChi)) * (4 * (a / 2))
      ring

def budget (B : Finset Sweep.Site) (d : ℕ) : ℝ :=
  ((9/2 : ℝ) * Real.exp (3 * factor betaChi)) * quota betaChi B d

theorem budget_nonneg (B : Finset Sweep.Site) (d : ℕ) : 0 ≤ budget B d :=
  mul_nonneg (by positivity) (quota_nonneg betaChi B d)

theorem tendsto_budget (B : Finset Sweep.Site) : Tendsto (budget B) atTop (𝓝 0) := by
  change Tendsto (fun d => ((9/2 : ℝ) * Real.exp (3 * factor betaChi)) * quota betaChi B d) atTop (𝓝 0)
  simpa only [mul_zero] using
    (small betaChi B).const_mul ((9/2 : ℝ) * Real.exp (3 * factor betaChi))

/-- The cost of digits past level d is bounded uniformly in the upper cutoff. -/
theorem toll_sum (B : Finset Sweep.Site) (k d : ℕ) :
    ∑ i ∈ block k B \ block d B, toll i ≤ budget B d := by
  by_cases h : d ≤ k
  · calc
      _ ≤ ∑ i ∈ block k B \ block d B,
          ((9/2 : ℝ) * Real.exp (3 * factor betaChi)) * (4 * price betaChi i.2) :=
        Finset.sum_le_sum fun i _ => toll_le_price i
      _ = ((9/2 : ℝ) * Real.exp (3 * factor betaChi)) *
          ∑ i ∈ block k B \ block d B, 4 * price betaChi i.2 := (Finset.mul_sum ..).symm
      _ ≤ budget B d := mul_le_mul_of_nonneg_left (remainder betaChi B h) (by positivity)
  · rw [Finset.sdiff_eq_empty_iff_subset.mpr (block_mono (le_of_not_ge h) (Subset.refl B)),
      Finset.sum_empty]
    exact budget_nonneg B d

/-- A pointwise triangle bound lifts to the Euclidean norm with the same weights. -/
theorem of_coord_bound {I : Type*} [Fintype I] (f x y : EuclideanSpace ℂ I)
    {a b : ℝ} (ha : 0 ≤ a) (hf : ∀ i, ‖f i‖ ≤ a * (‖x i‖ + 2 * ‖y i‖))
    (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b) : ‖f‖ ≤ 3 * a * b := by
  let mags (v : EuclideanSpace ℂ I) : EuclideanSpace ℝ I :=
    WithLp.toLp 2 fun i => ‖v i‖
  have hm (v : EuclideanSpace ℂ I) : ‖mags v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq]
  let w : EuclideanSpace ℝ I := a • (mags x + (2 : ℝ) • mags y)
  have hfw : ‖f‖ ≤ ‖w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    change ‖f i‖ ^ 2 ≤ (a * (‖x i‖ + 2 * ‖y i‖)) ^ 2
    exact pow_le_pow_left₀ (norm_nonneg _) (hf i) 2
  calc
    ‖f‖ ≤ ‖w‖ := hfw
    _ ≤ a * (‖mags x‖ + 2 * ‖mags y‖) := by
      rw [show w = a • (mags x + (2 : ℝ) • mags y) from rfl, norm_smul, Real.norm_of_nonneg ha]
      apply mul_le_mul_of_nonneg_left _ ha
      simpa only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
        norm_add_le (mags x) ((2 : ℝ) • mags y)
    _ ≤ a * (b + 2 * b) := by
      rw [hm x, hm y]
      exact mul_le_mul_of_nonneg_left (add_le_add hx (mul_le_mul_of_nonneg_left hy (by norm_num))) ha
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
