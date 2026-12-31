module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance.Kernel
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Holder
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Gap
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Hölder interpolation for a fixed group of bonds. The comparison
depends on the total strength of the perturbation, with no dependence
on the other bonds or on the charge under observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance

open Filter PhaseDiagram PhaseDiagram.XY
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

variable {δ t : ℝ}

private theorem interpolate_series {c : ℕ → ℝ} {F : ℝ → ℝ}
    (hc : ∀ n, 0 ≤ c n) (hs : ∀ s : ℝ, 0 ≤ s → HasSum (fun n => c n * s^n) (F s))
    (hδ : 0 < δ) (hδ' : δ < 1) (ht : 0 ≤ t) (ht' : t ≤ 2^δ) :
    F t ≤ F 1 ^ (1-δ) * F 2 ^ δ := by
  have h₁ : HasSum c (F 1) := by simpa using hs 1 zero_le_one
  have h₂ := hs 2 zero_le_two
  have hα := sub_pos.mpr hδ'
  refine le_of_tendsto_of_tendsto (hs t ht)
    ((h₁.rpow_const (Or.inr hα.le)).mul (h₂.rpow_const (Or.inr hδ.le))) ?_
  refine Eventually.of_forall fun s => ?_
  refine le_trans (Finset.sum_le_sum ?_)
    (Stiffness.Geometry.holder_split (s := s) hα hδ (by ring) (fun i _ => hc i)
      (fun i _ => mul_nonneg (hc i) (pow_nonneg zero_le_two i)))
  intro i _
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht' i) (hc i)).trans_eq ?_
  rw [Real.mul_rpow (hc i) (pow_nonneg zero_le_two i),← mul_assoc,
    ← Real.rpow_add' (hc i) (by ring_nf; exact one_ne_zero),sub_add_cancel,Real.rpow_one,
    ← Real.rpow_natCast_mul zero_le_two,← Real.rpow_mul_natCast zero_le_two,mul_comm δ]

variable {I E : Type} [Fintype I] [Fintype E] (q : E → Charge I) {A d : E → ℝ}

theorem mark_nonneg (ha : ∀ i, 0 ≤ A i) (p r : Charge I) :
    0 ≤ mark (XY.fourier q A) p r := by
  rw [mark,sub_nonneg,← Current.fourier_product,mul_comm]
  exact Current.fourier_product_lower q ha p r

private theorem mark_le_one (ha : ∀ i, 0 ≤ A i) (p r : Charge I) :
    mark (XY.fourier q A) p r ≤ 1 := by
  have h := mul_nonneg (fourier_nonneg q ha p) (fourier_nonneg q ha r)
  rw [mark]
  linarith only [h,Current.fourier_le_one q A (p*r),Current.fourier_le_one q A (p/r)]

omit [Fintype E] in
theorem lower_coupling (A d : E → ℝ) (u v : ℝ) :
    decrease (A + u • d) d (u-v) = A + v • d := by
  funext e
  simp only [decrease,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem mark_interpolate (ha : ∀ i, 0 ≤ A i) (hd : ∀ i, 0 ≤ d i)
    (hδ : 0 < δ) (hδ' : δ < 1) (ht : 1 ≤ t) (ht' : t ≤ 2^δ)
    (p r : Charge I) :
    mark (XY.fourier q (A + t • d)) p r ≤
      Real.exp (∑ e, d e) ^ 2 * mark (XY.fourier q (A + d)) p r ^ (1-δ) := by
  let Z (s : ℝ) := XY.partition q (A + s • d) 1
  let M := Real.exp (∑ e, d e)
  let H (s : ℝ) := mark (XY.fourier q (A + s • d)) p r
  have hp (s : ℝ) : 0 < Z s := XY.partition_pos ..
  have hn (s : ℝ) (hs : 0 ≤ s) : ∀ e, 0 ≤ (A + s • d) e :=
    fun e => add_nonneg (ha e) (mul_nonneg hs (hd e))
  have hm : 0 < M := Real.exp_pos _
  have ht₂ : t ≤ 2 := ht'.trans (by simpa using
    Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hδ'.le)
  have hz₁ : Z 1 ≤ M * Z t := by
    have h := (partition_bounds q (A + t • d) hd 1
      (show t-1 ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)).2
    rwa [lower_coupling] at h
  have hz₂ : Z 2 ≤ M * Z t := by
    have h := partition_le_exp q (A + (2:ℝ) • d) hd 1
      (show 2-t ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
    rwa [lower_coupling] at h
  have h₁ : 0 ≤ H 1 := mark_nonneg q (hn _ zero_le_one) _ _
  have h₂ : 0 ≤ H 2 := mark_nonneg q (hn _ zero_le_two) _ _
  have hα := sub_pos.mpr hδ'
  let B := 2 * (M * Z t)^2
  have hB : 0 < B := mul_pos zero_lt_two (sq_pos_of_pos (mul_pos hm (hp t)))
  have hb₁ : 2 * Z 1 ^ 2 * H 1 ≤ B * H 1 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hp _).le hz₁ _) zero_le_two) h₁
  have hb₂ : 2 * Z 2 ^ 2 * H 2 ≤ B :=
    (mul_le_of_le_one_right (by positivity) (mark_le_one q (hn _ zero_le_two) _ _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp _).le hz₂ _) zero_le_two)
  obtain ⟨c,hc,hs⟩ := mark_series q ha hd p r
  have he := interpolate_series (F := fun s => 2 * Z s ^ 2 * H s)
    hc hs hδ hδ' (zero_le_one.trans ht) ht'
  have hh : H 1 = mark (XY.fourier q (A + d)) p r := by simp only [H,one_smul]
  rw [← hh]
  apply le_of_mul_le_mul_left _ (mul_pos zero_lt_two (sq_pos_of_pos (hp t)))
  refine he.trans ((mul_le_mul
    (Real.rpow_le_rpow (mul_nonneg (by positivity) h₁) hb₁ hα.le)
    (Real.rpow_le_rpow (mul_nonneg (by positivity) h₂) hb₂ hδ.le)
    (Real.rpow_nonneg (mul_nonneg (by positivity) h₂) _)
    (Real.rpow_nonneg (mul_nonneg hB.le h₁) _)).trans_eq ?_)
  rw [Real.mul_rpow hB.le h₁,mul_right_comm,← Real.rpow_add hB,sub_add_cancel,Real.rpow_one]
  change 2 * (M * Z t)^2 * H 1 ^ (1-δ) = 2 * Z t ^ 2 * (M ^ 2 * H 1 ^ (1-δ))
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance
end
