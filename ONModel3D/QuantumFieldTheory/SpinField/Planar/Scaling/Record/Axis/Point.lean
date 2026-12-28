module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Box
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Shell
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position
import Mathlib.Tactic.FieldSimp

/-! Double the observed mass by moving the outer radius. Reflection
then gives a lower bound at the original axis point. Using the two
absolute susceptibility powers at different radii yields a uniform
improvement over inverse square decay throughout the cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open MeasureTheory NonGaussian Threshold

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p c : ℝ}

/-- The exponent in the first inequality of growth (3), expressed
in terms of the actual mass at the prescribed radius. -/
theorem axial_of_lower (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p) (hc : 0 < c)
    (hl : ∀ R : ℕ, 1 ≤ R → c * (R : ℝ)^p ≤ boxSum ν R) :
    ∃ d : ℝ, 0 < d ∧ ∀ R : ℕ, d * (boxSum ν R)^(1 - 3/p) ≤ axial ν R := by
  let B := max 1 (2/c)
  have hb : 1 ≤ B := le_max_left ..
  have hB := zero_lt_one.trans_le hb
  refine ⟨(54 * (2 * B^p⁻¹)^3)⁻¹,by positivity,fun R => ?_⟩
  let u := (B * boxSum ν R)^p⁻¹
  let L := ⌈u⌉₊
  have hx := boxSum_pos hν R
  have hu : 1 ≤ u := Real.one_le_rpow
    (one_le_mul_of_one_le_of_one_le hb (one_le_boxSum hν R)) (by positivity)
  have hu' := zero_lt_one.trans_le hu
  have hL : 1 ≤ L := Nat.ceil_pos.mpr hu'
  have hf : (L : ℝ) ≤ 2 * u :=
    (Nat.ceil_lt_add_one hu'.le).le.trans (by linarith only [hu])
  have h₂ : 2 * boxSum ν R ≤ boxSum ν L := by
    have he : u^p = B * boxSum ν R := by
      rw [show u = (B * boxSum ν R)^p⁻¹ from rfl, ← Real.rpow_mul (by positivity),
        inv_mul_cancel₀ hp.ne', Real.rpow_one]
    calc
      _ ≤ (c * B) * boxSum ν R := mul_le_mul_of_nonneg_right
        ((div_le_iff₀' hc).mp (le_max_right _ _)) hx.le
      _ = c * u^p := by rw [he,mul_assoc]
      _ ≤ c * (L : ℝ)^p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu'.le (Nat.le_ceil u) hp.le) hc.le
      _ ≤ _ := hl L hL
  have hr : R ≤ L := by
    by_contra! h
    linarith only [h₂,boxSum_mono hν h.le,hx]
  have hs := axial_lower_of_half hν hL hr (by linarith only [h₂])
  have hL' : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  refine le_trans ?_ hs
  calc
    _ = (1/54) * (boxSum ν R / (2*u)^3) := by
      unfold u
      rw [Real.rpow_sub hx,Real.rpow_one,Real.mul_rpow hB.le hx.le,
        show (3:ℝ)/p = p⁻¹ * (↑(3:ℕ) : ℝ) by push_cast; ring,
        Real.rpow_mul_natCast hx.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div₀ (boxSum_pos hν L).le (boxSum_mono hν hr)
      (by positivity) (pow_le_pow_left₀ hL'.le hf 3)) (by norm_num)

/-- No selected sequence of radii is needed for this separated-point
estimate. The exponent is strictly better than minus two. -/
theorem point_lower (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ R : ℕ, 1 ≤ R → ∀ x ∈ box R,
      c * (R : ℝ)^(-2 + δ) ≤ twoPoint ν x := by
  obtain ⟨ε,C,hε,hε',hC,hu⟩ := upper hν
  let p := 3/2 - ε/8
  have hp : 1 < p := by unfold p; linarith only [hε']
  have hp' : p < 3/2 := by unfold p; linarith only [hε]
  have hp₀ := zero_lt_one.trans hp
  obtain ⟨c,hc,hl⟩ := lower hν hp hp'
  obtain ⟨d,hd,ha⟩ := axial_of_lower hν hp₀ hc hl
  let t := 1 - 3/p
  have ht : t ≤ 0 := sub_nonpos.mpr ((one_le_div hp₀).mpr (by linarith only [hp']))
  have hδ : 0 < 2 + (2-ε)*t := by
    apply pos_of_mul_pos_right _ hp₀.le
    unfold t
    rw [mul_comm p,add_mul,mul_assoc,sub_mul 1,div_mul_cancel₀ _ hp₀.ne']
    unfold p
    nlinarith only [hε,sq_nonneg ε]
  refine ⟨2 + (2-ε)*t, d * (C * (3:ℝ)^(2-ε))^t,hδ,by positivity,
    fun R hR x hx => ?_⟩
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hy : axial ν (3*R) ≤ twoPoint ν x :=
    Charge.twoPoint_axis_le hν (Charge.Cube.l1_le hx)
  refine le_trans ?_ ((ha (3*R)).trans hy)
  have h := hu (3*R) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hr.le,← mul_assoc] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (boxSum_pos hν _) h ht) hd.le)
  rw [neg_add_cancel_left,Real.rpow_mul hr.le,
    mul_assoc,← Real.mul_rpow (by positivity) (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
