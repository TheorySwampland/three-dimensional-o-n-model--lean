module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Slow

/-! # The two rounded scales and the magnetic order -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Report

open Rotation Critical NonGaussian QFTInfra.Foundation
open Critical.Interaction hiding radius

def outerSize (n : ℕ) : ℝ := ⌊(Real.log (n : ℝ)) ^ (1 / 200 : ℝ)⌋₊

theorem outerSize_tendsto : Tendsto outerSize atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))

variable {α κ : ℝ} {n : ℕ}

theorem order_bound (ha : 0 < α) (hn : 1 ≤ outerSize n) :
    (reportSize α n : ℝ) ^ 18 ≤ outerSize n ^ α := by
  have h := zero_le_one.trans hn
  have hm : (reportSize α n : ℝ) ≤ outerSize n ^ (α / 20) :=
    Nat.floor_le (Real.rpow_nonneg h _)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 18).trans ?_
  rw [← Real.rpow_mul_natCast h]
  apply Real.rpow_le_rpow_of_exponent_le hn
  norm_num
  linarith

theorem outer_log (hn : 0 < n) : outerSize n ^ 200 ≤ Real.log (n : ℝ) := by
  have h := Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
  have hm : outerSize n ≤ (Real.log (n : ℝ)) ^ (1 / 200 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg h _)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 200).trans_eq ?_
  rw [← Real.rpow_mul_natCast h]
  norm_num

theorem order_small (ha : 0 < α) (ha' : α ≤ 1) (hn : 1 ≤ outerSize n) :
    (reportSize α n : ℝ) ^ 18 ≤ outerSize n :=
  (order_bound ha hn).trans
    ((Real.rpow_le_rpow_of_exponent_le hn ha').trans_eq (Real.rpow_one _))

theorem mesh_large (ha : 0 < α) (ha' : α ≤ 1) (hk : κ ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (2 * outerSize n ^ 5) ≤ (n : ℝ) * reportScale α κ n / 2 := by
  filter_upwards [outerSize_tendsto.eventually_ge_atTop 64, (tendsto_size ha).eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n hn hl hp
  have h₁ : 1 ≤ outerSize n := by linarith
  have h₂ : (1 : ℝ) ≤ (reportSize α n : ℝ) := by exact_mod_cast hl
  have he := ((Real.rpow_le_rpow_of_exponent_le h₂ hk).trans_eq (Real.rpow_one _)).trans
    ((le_self_pow₀ h₂ (by decide : (18 : ℕ) ≠ 0)).trans (order_small ha ha' h₁))
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), reportScale]
  refine (mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp 1 by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le).trans ?_

  rw [← Real.exp_log (Nat.cast_pos.mpr hp), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [power_step hn (show 5 < 200 by decide), power_step hn (show 1 < 200 by decide),
    hn, outer_log hp, he]

variable {ν : Grid.Law} {W : Grid.Window} {k : ℝ}

theorem eventually_schedule (ha : 0 < α) (ha' : α ≤ 1) (hk : 4 ≤ k)
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Control ν R N)
    (hr : ∀ᶠ N : ℝ in atTop, ∀ R ≥ Real.exp (2 * N ^ 5),
      ∀ m : ℕ, (m : ℝ) ≤ 2 * N ^ α → PlaneBound ν R N m) :
    ∀ᶠ n : ℕ in atTop, ∀ R ≥ Real.exp (2 * outerSize n ^ 5),
      Schedule ν W k R (outerSize n) (reportSize α n) := by
  obtain ⟨b, hb⟩ := hc
  filter_upwards [outerSize_tendsto.eventually_ge_atTop 1, outerSize_tendsto.eventually_ge_atTop b,
    outerSize_tendsto.eventually hr,
    (tendsto_natCast_atTop_atTop.comp (tendsto_size ha)).eventually_ge_atTop (floorCost W k)]
    with n hn hn' he hl R hR

  have h₁ : b ≤ R := by
    linarith only [le_self_pow₀ hn (by decide : (5 : ℕ) ≠ 0), hn, hn', hR,
      Real.add_one_le_exp (2 * outerSize n ^ 5)]
  refine ⟨hb R h₁ _ hn', hR, hk, hl, order_small ha ha' hn, he R hR _ ?_⟩
  rw [Nat.cast_pow]
  linarith only [order_bound ha hn, Real.rpow_nonneg (zero_le_one.trans hn) α]

end Report

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
