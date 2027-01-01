module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Contract.Patch
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sensor reads a weight of dimension Δ, while the spherical
volume uses dimension zero. Their ratio differs from one by at
most a constant times the contracted curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Contract

open Critical MeasureTheory Filter Set Real Sphere
open QFTInfra.Foundation (Point)
open scoped Topology

variable {Δ s L : ℝ}

def massRatio (Δ s L : ℝ) := (∫ x, flatWeight Δ (s/L^2) x) / flatMass (s/L^2)

theorem pole_scaled (Δ : ℝ) (hs : 0 < s) (hL : side s ≤ L) (x : Point 2) :
    poleTest Δ hs hL x = flatWeight Δ (s/L^2) (L • x) := by
  rw [poleTest_apply,flat_test hL,flatWeight,Stress.Geometry.radius_smul (length_pos hL).le,
    mul_pow,← mul_assoc,curvature_mul hL,chord]

theorem pole_mass (Δ : ℝ) (hs : 0 < s) (hL : side s ≤ L) :
    (∫ x, poleTest Δ hs hL x) / capVolume s L = massRatio Δ s L := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Point 2))
    (flatWeight Δ (s/L^2)) L (hR := (length_pos hL).le)
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rw [hd,smul_eq_mul] at h
  simp_rw [pole_scaled Δ hs hL]
  rw [massRatio,h,capVolume,mul_div_mul_left _ _ (inv_ne_zero (pow_pos (length_pos hL) 3).ne')]

theorem flat_ratio_le (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (x : Point 2) :
    flatWeight 0 u x ≤ flatWeight Δ u x ∧ flatWeight Δ u x ≤ (1+24*u)*flatWeight 0 u x := by
  let a := 1+u*QFTInfra.Foundation.radius x^2/4
  have ha : 1 ≤ a := le_add_of_nonneg_right (div_nonneg (mul_nonneg hu.1 (sq_nonneg _)) (by norm_num))
  have hp := zero_lt_one.trans_le ha
  have eq : flatWeight Δ u x = a^Δ * flatWeight 0 u x := by
    rw [flatWeight,flatWeight,← mul_assoc,← rpow_add hp]
    have h : Δ + -(3-(0:ℝ)) = -(3-Δ) := by ring
    rw [h]
  rw [eq]
  have hn := flatWeight_nonneg 0 hu.1 x
  refine ⟨le_mul_of_one_le_left hn (one_le_rpow ha hΔ.1.le),?_⟩
  by_cases hx : x ∈ tsupport (flatWeight 0 u)
  · have hm := flatWeight_support 0 hu hx
    rw [Metric.mem_closedBall,dist_zero_right] at hm
    have hr : QFTInfra.Foundation.radius x ≤ 4 := by
      have hrad : QFTInfra.Foundation.radius x ≤ 2 * ‖x‖ := Collision.Ring.radius_le_two_norm x
      linarith only [hrad,hm]
    have hr' : QFTInfra.Foundation.radius x ^ 2 ≤ 4 ^ 2 :=
      pow_le_pow_left₀ (sqrt_nonneg _) hr 2
    have hb : a ≤ 1+4*u := by
      unfold a
      linarith only [mul_le_mul_of_nonneg_left hr' hu.1]
    refine mul_le_mul_of_nonneg_right ?_ hn
    calc
      _ ≤ a ^ (2:ℝ) := rpow_le_rpow_of_exponent_le ha (by linarith only [hΔ.2])
      _ = a ^ 2 := by norm_num
      _ ≤ (1+4*u)^2 := pow_le_pow_left₀ hp.le hb 2
      _ ≤ 1+24*u := by nlinarith only [mul_le_mul_of_nonneg_left hu.2 hu.1]
  · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,mul_zero]

theorem massRatio_bound (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hs : 0 < s) (hL : side s ≤ L) :
    1 ≤ massRatio Δ s L ∧ massRatio Δ s L ≤ 1 + 24*(s/L^2) := by
  have hu := curvature_closed hs hL
  have hm := flatMass_pos hu
  have hf := flatWeight_integrable 0 hu
  have hg := flatWeight_integrable Δ hu
  rw [massRatio,le_div_iff₀ hm,div_le_iff₀ hm,one_mul]
  refine ⟨integral_mono hf hg (fun x => (flat_ratio_le hΔ hu x).1),?_⟩
  unfold flatMass
  rw [← integral_const_mul]
  exact integral_mono hg (hf.const_mul _) fun x => (flat_ratio_le hΔ hu x).2

theorem massRatio_limit (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hs : 0 < s) :
    Tendsto (massRatio Δ s) atTop (𝓝 1) := by
  have ht : Tendsto (fun L : ℝ => s/L^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have hu := (ht.const_mul 24).const_add 1
  rw [mul_zero,add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    ((eventually_ge_atTop (side s)).mono fun _ hL => (massRatio_bound hΔ hs hL).1)
    ((eventually_ge_atTop (side s)).mono fun _ hL => (massRatio_bound hΔ hs hL).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Contract
end
