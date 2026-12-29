module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Cost.Pair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! For fixed moment and calibration constants the precision loss is
polynomial in the panel scale. Comparing the two radii needs only
monotonicity of the box sum in one and the same temperature row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Cost

open Filter NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Window.Bridge.High
open Equator.Window.Prediction
open scoped Topology

variable {D C p N β : ℝ} {R r : ℕ}

private theorem shrink_bound (C p D : ℝ) (d : ℕ) :
    ∃ T ≥ (0:ℝ), ∀ N ≥ (1:ℝ),
      shrink 16 C ((3-p)/2) ((6*N^d)*D^2)^2 ≤ T * N^d := by
  let B := (1+tariff 16)*(6*D^2)*C^2 / Profile.tolerance C ((3-p)/2)
  refine ⟨Real.sqrt (8*(1+B^2)),Real.sqrt_nonneg _,?_⟩
  intro x hx
  have hx' := zero_lt_one.trans_le hx
  have h : 1 ≤ (x^d)^2 := one_le_pow₀ (one_le_pow₀ hx)
  have he : (1+tariff 16)*((6*x^d)*D^2)*C^2 / Profile.tolerance C ((3-p)/2) = B*x^d := by
    unfold B
    ring
  rw [shrink,Real.sq_sqrt (Real.sqrt_nonneg _),he,mul_pow,
    ← Real.sqrt_sq (pow_nonneg hx'.le d),← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_assoc (8:ℝ),add_mul,one_mul,Real.sq_sqrt (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (add_le_add h le_rfl) (by norm_num)

private theorem box_loss (hβ : β ∈ Set.Icc (betaChi/2) betaChi) {Z : ℝ}
    (hZ : 0 ≤ Z) (hr : 1 ≤ R) (hR : R ≤ r) (hs : (r:ℝ) ≤ Z*R) :
    Equator.Window.Prediction.magnetic (XY.freeState β) R ^ 2 ≤ Z^3 * (boxSum (XY.freeState β) r / (r:ℝ)^3) := by
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  have hr' : 0 < (r:ℝ) := hR'.trans_le (Nat.cast_le.mpr hR)
  have hm := Length.in_band hβ
  have h : 0 < boxSum (XY.freeState β) R := Length.positive hm R
  rw [Equator.Window.Prediction.magnetic,Real.sq_sqrt (div_nonneg h.le (by positivity)),
    ← mul_div_assoc,div_le_div_iff₀ (by positivity)
    (by positivity)]
  calc
    _ ≤ boxSum (XY.freeState β) r * (Z*((R:ℝ)+1))^3 := by
      refine mul_le_mul (Length.mono hm hR) (pow_le_pow_left₀ hr'.le
        (hs.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hZ)) _)
        (by positivity) (Length.positive hm _).le
    _ = _ := by ring

theorem polynomial (_hD : 1 ≤ D) (_hC : 1 ≤ C) (_hp : 3/2 < p) (_hp' : p ≤ 2) (d : ℕ) :
    ∃ K : ℕ, ∀ᶠ N : ℝ in atTop, ∀ β ∈ Set.Icc (betaChi/2) betaChi,
      ∀ R r : ℕ, 1 ≤ R → R ≤ r → (r:ℝ) ≤ N^d*R →
        rate D C p R (6*N^d) β ≤ N^K * boxSum (XY.freeState β) r / (r:ℝ)^3 := by
  obtain ⟨T,hT,hh⟩ := shrink_bound C p D d
  let B := 2*(4*C*C)^2 * D^2
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨1+d+d*3,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (B*T)] with N hN hT'
  intro β hβ R r hr hR hs
  have hM := box_loss hβ (pow_nonneg (zero_le_one.trans hN) d) hr hR hs
  have hb := Length.positive (Length.in_band hβ) r
  let L := shrink 16 C ((3-p)/2) ((6*N^d)*D^2)
  have hL : B*L^2 ≤ N*N^d :=
    (mul_le_mul_of_nonneg_left (hh N hN) hB).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hT' (by positivity))
  calc
    _ = B*L^2 * Equator.Window.Prediction.magnetic (XY.freeState β) R ^ 2 := by unfold rate B L; ring
    _ ≤ N*N^d * ((N^d)^3 * (boxSum (XY.freeState β) r / (r:ℝ)^3)) :=
      mul_le_mul hL hM (sq_nonneg _) (by positivity)
    _ = _ := by rw [pow_add,pow_add,pow_one,pow_mul]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Cost
end
