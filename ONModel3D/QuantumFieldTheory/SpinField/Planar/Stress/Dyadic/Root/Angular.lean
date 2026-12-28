module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Rounding

/-! A margin in the angular scale. Half the rounded outer size
allows the stronger radius requirement of the plane estimate on
both adjacent meshes without changing the report size or the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Filter Chain.Report

namespace Nets

variable {α κ : ℝ} {n : ℕ}

def angular (n : ℕ) : ℝ := outerSize n / 2

theorem angular_tendsto : Tendsto angular atTop atTop :=
  outerSize_tendsto.atTop_div_const (by norm_num : (0:ℝ) < 2)

theorem order_half (hp : Parameters α κ) (hn : 1 ≤ outerSize n)
    (ht : 2 ≤ (reportSize α n : ℝ)) :
    (reportSize α n : ℝ) ^ 18 ≤ angular n := by
  have h := zero_le_one.trans hn
  have hm : (reportSize α n : ℝ) ≤ outerSize n ^ (α / 20) :=
    Nat.floor_le (Real.rpow_nonneg h _)
  have hu : (reportSize α n : ℝ) ^ 20 ≤ outerSize n := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 20).trans ?_
    rw [← Real.rpow_mul_natCast h]
    refine (Real.rpow_le_rpow_of_exponent_le hn ?_).trans_eq (Real.rpow_one _)
    norm_num
    linarith only [hp.alpha_le]
  rw [angular,le_div_iff₀ zero_lt_two]
  exact (mul_le_mul_of_nonneg_left
    (ht.trans (le_self_pow₀ (by linarith : 1 ≤ (reportSize α n : ℝ)) (by decide : (2:ℕ) ≠ 0)))
    (by positivity)).trans (by rw [← pow_add]; exact hu)

theorem order_angular (hp : Parameters α κ) (hn : 1 ≤ outerSize n) :
    (reportSize α n : ℝ) ^ 18 ≤ 2 * angular n ^ α := by
  have hx : 0 ≤ angular n := by unfold angular; positivity
  have he : outerSize n = 2 * angular n := by unfold angular; ring
  refine (order_bound hp.alpha hn).trans ?_
  rw [he,Real.mul_rpow zero_le_two hx]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le one_le_two hp.alpha_le).trans_eq (Real.rpow_one _))
    (by positivity)

theorem angular_log (hn : 64 ≤ outerSize n) (hn' : 0 < n) :
    angular n ^ 200 + 1 + outerSize n ≤ Real.log (n:ℝ) := by
  have h₀ : 0 ≤ outerSize n := by linarith
  have h₁ : 0 ≤ angular n := by unfold angular; positivity
  have h₂ : 2 * angular n = outerSize n := by unfold angular; ring
  have h₃ : 2 * angular n ^ 200 ≤ outerSize n ^ 200 := by
    rw [pow_succ (angular n) 199,pow_succ (outerSize n) 199,mul_left_comm,h₂]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₁ (by linarith only [h₁,h₂]) _) h₀
  have h₄ : 2 * (outerSize n + 1) ≤ outerSize n ^ 200 := by
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ outerSize n)
      (show (2:ℕ) ≤ 200 by decide))
    nlinarith [sq_nonneg (outerSize n - 64)]
  linarith only [h₃,h₄,outer_log hn']

theorem angular_mesh (hp : Parameters α κ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (angular n ^ 200) ≤ Mesh.length (reportScale α κ) n / 2 := by
  filter_upwards [outerSize_tendsto.eventually_ge_atTop 64,
    (tendsto_size hp.alpha).eventually_ge_atTop 1,eventually_gt_atTop 0] with n hn hl hp'
  have h₁ : 1 ≤ outerSize n := by linarith
  have h₂ : (1:ℝ) ≤ reportSize α n := by exact_mod_cast hl
  have he := ((Real.rpow_le_rpow_of_exponent_le h₂ hp.kappa_lt.le).trans_eq
    (Real.rpow_one _)).trans ((le_self_pow₀ h₂ (by decide : (18:ℕ) ≠ 0)).trans
      (order_small hp.alpha hp.alpha_le h₁))
  rw [Mesh.length,le_div_iff₀ zero_lt_two,reportScale]
  refine (mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp 1 by
    linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_log (Nat.cast_pos.mpr hp'),← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [angular_log hn hp',he]

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
