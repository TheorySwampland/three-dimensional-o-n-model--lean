module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! An axial low-frequency multiplier stays contractive on every strictly interior time strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Sharp

open Set Filter MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Rotation
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R ε : ℝ}
    {K H : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem cutoff (hε : 0 < ε) : ∃ R : ℝ, 1 ≤ R ∧ 3*R^(-(1/2:ℝ)) ≤ ε := by
  have he := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).const_mul 3
  rw [mul_zero] at he
  exact ((eventually_ge_atTop 1).and (he.eventually_le_const hε)).exists

theorem strip_norm (D : Cone.Modes K 3 R) (π : Cone.Rep K H)
    (hR : 1 ≤ R) (he : 3*R^(-(1/2:ℝ)) ≤ ε)
    {k : ℕ} {z : ℂ} (hz : (1+ε)*|z.im| ≤ k) :
    ‖D.transfer π 0 ((k:ℂ)/R) (z/R) 0‖ ≤ 1 := by
  have hR₀ := zero_lt_one.trans_le hR
  refine (NonUnitalStarAlgHom.norm_apply_le π _).trans ?_
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x => ?_
  change ‖Cone.multiplier R 0 ((k:ℂ)/R) (z/R) 0 (D.energy x) (D.px x) (D.py x)‖ ≤ 1
  obtain ⟨hE,_,hp⟩ := D.lowP x
  have h₁ : |z.im * D.px x| ≤ (k:ℝ)*D.energy x := by
    rw [abs_mul]
    have h₂ : |D.px x| ≤ (1+ε)*D.energy x :=
      hp.trans (mul_le_mul_of_nonneg_right (by linarith : 1+3*R^(-(1/2:ℝ)) ≤ 1+ε) hE)
    exact (mul_le_mul_of_nonneg_left h₂ (abs_nonneg z.im)).trans
      ((by ring : |z.im| * ((1+ε)*D.energy x) = (1+ε)*|z.im| * D.energy x).le.trans
        (mul_le_mul_of_nonneg_right hz hE))
  rw [Cone.norm_multiplier,Real.exp_le_one_iff,neg_nonpos]
  have hₖ : (((k:ℂ)/R).re) = (k:ℝ)/R := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re]
  have hz' : (z/R).im = z.im/R := by
    simp [div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_im]
  simp only [Cone.time,Cone.space,Complex.cos_zero,Complex.sin_zero,mul_one,mul_zero,
    zero_mul,add_zero,sub_zero,hₖ,hz',Complex.zero_im]
  apply mul_nonneg hR₀.le
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
  exact div_nonneg (by linarith only [neg_le_of_abs_le h₁]) hR₀.le

theorem shift_entire (D : Cone.Modes K 3 R) (π : Cone.Rep K H) (k : ℕ) (x y : H) :
    Differentiable ℂ (fun z : ℂ => inner ℂ x (D.transfer π 0 ((k:ℂ)/R) (z/R) 0 y)) := by
  have hd : Differentiable ℂ (fun z : ℂ => D.transfer π 0 ((k:ℂ)/R) (z/R) 0) :=
    fun z => D.differentiableAt_transfer π (differentiableAt_const _) (differentiableAt_const _)
      (differentiableAt_id.div_const _) (differentiableAt_const _)
  exact (innerSL ℂ x).differentiable.comp
    ((ContinuousLinearMap.apply ℂ H y).differentiable.comp hd)

end Sharp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
