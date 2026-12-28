module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Numerator
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Dual testing of full and compressed likelihoods
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian

open MeasureTheory ProbabilityTheory Gap.Report

variable {I : Type} [Fintype I] {a b c t u : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S U : Ω → Table I} {f D : Table I → ℝ} {B d : ℝ}

theorem energy_test (hD : Integrable D (law I))
    (hi : Integrable (fun z => D z ^ 2) (law I))
    (he : Flow.energy (law I) D ≤ d^2) (hd : 0 ≤ d)
    (hB : 0 ≤ B) (hf : Test f B) :
    (∫ z, D z * f z ∂law I) ≤ d * B := by
  have hmem : MemLp (fun z => |D z|) 2 (law I) :=
    (memLp_two_iff_integrable_sq hD.abs.aestronglyMeasurable).mpr
      (by simpa only [sq_abs] using hi)
  have hh := StatisticalMechanics.Stiffness.Stem.sq_integral_le hmem
  simp only [sq_abs] at hh
  have hx := le_of_sq_le_sq (hh.trans he) hd
  have hint := hD.mul_bdd hf.1.aestronglyMeasurable (c := B)
    (.of_forall fun z => (Real.norm_eq_abs _).le.trans (hf.2 z))
  refine (integral_mono hint (hD.abs.mul_const B) (fun z => ?_)).trans ?_
  · refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.2 z) (abs_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hx hB

theorem signed_test {w : Ω → ℝ} (hw : Measurable w) :
    ∃ F : Ω → ℝ, Test F 1 ∧ ∀ σ, F σ * w σ = |w σ| := by
  refine ⟨fun σ => if 0 ≤ w σ then 1 else -1, ⟨?_,?_⟩,?_⟩
  · exact Measurable.ite (measurableSet_le measurable_const hw) measurable_const measurable_const
  · intro σ
    dsimp only
    split <;> norm_num
  · intro σ
    dsimp only
    split
    · rename_i h
      rw [one_mul,abs_of_nonneg h]
    · rename_i h
      rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]

theorem test_by_numerator (hS : Measurable S) (hU : Measurable U) (hf : Test f B) :
    ∃ F : Ω → ℝ, Test F 1 ∧ mismatch μ S U f =
      ∫ z, (numerator μ S F - numerator μ U F) z * f z ∂law I := by
  have hm := (smooth_test hf).1
  obtain ⟨F,hF,he⟩ := signed_test (show Measurable
    (fun σ => smooth f (S σ) - smooth f (U σ)) from
      (hm.comp hS).sub (hm.comp hU))
  have hs : Integrable (fun σ => F σ * smooth f (S σ)) μ :=
    (hF.mul ((smooth_test hf).comp hS)).integrable μ
  have hu : Integrable (fun σ => F σ * smooth f (U σ)) μ :=
    (hF.mul ((smooth_test hf).comp hU)).integrable μ
  refine ⟨F,hF,?_⟩
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (numerator_mul_integrable hS hF hf)
    (numerator_mul_integrable hU hF hf), numerator_read hS hF hf, numerator_read hU hF hf,
    ← integral_sub hs hu]
  simp only [← mul_sub,he,mismatch]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian
end
