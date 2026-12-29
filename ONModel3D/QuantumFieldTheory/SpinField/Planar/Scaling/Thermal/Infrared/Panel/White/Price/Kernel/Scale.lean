module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Budget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local neighbor price measured in the common temperature row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price

open Finset StatisticalMechanics PhaseDiagram NonGaussian NonGaussian.Threshold
open Equator.Window.Ramp.Budget.Plan.Scale
open scoped BigOperators
variable {ν : State} {α C : ℝ} {R : ℕ}

private theorem short_radius {r : ℕ} {N u δ : ℝ}
    (hr : 1 ≤ r) (hN : 1 ≤ N) (hu : 0 ≤ u) (hδ : 0 ≤ δ) :
    (radius r N (u+δ) : ℝ) / radius r N u ≤ 2 * N ^ δ := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (radius_pos hr hN hu))]
  calc
    _ ≤ (r : ℝ) * N ^ (u + δ) := (radius_bound hr hN (add_nonneg hu hδ)).2
    _ = (((r : ℝ) * N ^ u) / 2) * (2 * N ^ δ) := by
      rw [Real.rpow_add (zero_lt_one.trans_le hN)]
      ring
    _ ≤ _ := by
      rw [mul_comm (2 * N ^ δ)]
      exact mul_le_mul_of_nonneg_right (radius_bound hr hN hu).1.le (by positivity)

theorem axial_price (a : Power.Row ν α C R) {r t : ℕ} {N u x δ : ℝ}
    (hr : 1 ≤ r) (hN : 1 < N) (hcap : radius r N 1 ≤ R)
    (hu : 0 ≤ u) (hδ : 0 ≤ δ) (huδ : u + δ ≤ 1) (hx : x ≤ 1)
    (ht : 1 ≤ t) (htx : t ≤ radius r N x) :
    axial ν t / axial ν (radius r N (u+δ)) ≤
      C^4 * (2:ℝ)^(3/2-2*α) * N^(Q ν r N u - Q ν r N x + 2*δ) *
        ((radius r N x : ℝ) / t) ^ (3/2-2*α) := by
  let ρ := 3/2-2*α
  let i := radius r N u
  let j := radius r N (u+δ)
  let k := radius r N x
  have hn := zero_lt_one.trans hN
  have hρ : 0 ≤ ρ := by dsimp [ρ]; linarith only [a.small]
  have hρ' : ρ ≤ 2 := by dsimp [ρ]; linarith only [a.pos]
  have hkR : k ≤ R := (radius_mono r hN.le hx).trans hcap
  have hjR : j ≤ R := (radius_mono r hN.le huδ).trans hcap
  have hi := radius_pos hr hN.le hu
  have hij : i ≤ j := radius_mono r hN.le (le_add_of_nonneg_right hδ)
  have h₁ := axial_upper a ht htx hkR
  have h₂ : axial ν i / axial ν j ≤ C^2 * (2:ℝ)^ρ * N^(2*δ) := by
    calc
      _ ≤ C^2 * ((j : ℝ) / i) ^ ρ := axial_upper a hi hij hjR
      _ ≤ C^2 * (2*N^δ)^ρ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (short_radius hr hN.le hu hδ) hρ) (sq_nonneg _)
      _ = C^2 * (2:ℝ)^ρ * N^(δ*ρ) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn.le _), Real.rpow_mul hn.le, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN.le
        (by nlinarith only [hρ', hδ, mul_nonneg hδ (sub_nonneg.mpr hρ')])) (by positivity)
  have hp := a.free.axial_pos
  let e := Q ν r N u - Q ν r N x
  have he : axial ν k / axial ν i = N ^ e := (Power.Row.magnetic_power a.free hN r x u).symm
  calc
    _ = (axial ν t / axial ν k) * (axial ν k / axial ν i) * (axial ν i / axial ν j) := by
      change axial ν t / axial ν j = _
      field_simp [(hp i).ne', (hp j).ne', (hp k).ne']
    _ ≤ (C^2 * ((k : ℝ) / t)^ρ) * (N^e) * (C^2 * (2:ℝ)^ρ * N^(2*δ)) := by
      rw [he]
      exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hn.le _)) h₂
        (div_nonneg (hp i).le (hp j).le) (by positivity)
    _ = _ := by
      change _ = C^4 * (2:ℝ)^ρ * N^(e+2*δ) * ((k : ℝ) / t)^ρ
      rw [Real.rpow_add hn]
      ring

theorem nearest_price {ι : Type*} (S : Finset ι) (p : ι → Site) (i : ι)
    {Y X H N σ ρ : ℝ} (hY : 0 ≤ Y) (hX : 0 ≤ X) (hH : 0 ≤ H)
    (hN : 1 ≤ N) (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2)
    (h : Y ≤ H * N^σ ∨ ∃ j ∈ S,
      Y ≤ H * N^σ * (X / (1 + (Equator.Window.Prediction.gap (p i) (p j) : ℝ)))) :
    Y^ρ ≤ H^ρ * N^(2*σ) * (1 + ∑ j ∈ S, kernel X ρ (p i) (p j)) := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hbase : (H*N^σ)^ρ ≤ H^ρ * N^(2*σ) := by
    rw [Real.mul_rpow hH (Real.rpow_nonneg hn.le _), ← Real.rpow_mul hn.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN
      (by nlinarith only [hσ, hρ', mul_nonneg hσ (sub_nonneg.mpr hρ')])) (Real.rpow_nonneg hH _)
  rcases h with h | ⟨j,hj,h⟩
  · exact ((Real.rpow_le_rpow hY h hρ).trans hbase).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right
        (sum_nonneg fun j _ => kernel_nonneg hX ρ _ _)))
  · refine (Real.rpow_le_rpow hY h hρ).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← kernel_gap]
    exact mul_le_mul hbase
      ((single_le_sum (f := fun j => kernel X ρ (p i) (p j)) (fun j _ => kernel_nonneg hX ρ _ _) hj)
        |>.trans (le_add_of_nonneg_left zero_le_one))
      (kernel_nonneg hX ρ _ _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price
end
