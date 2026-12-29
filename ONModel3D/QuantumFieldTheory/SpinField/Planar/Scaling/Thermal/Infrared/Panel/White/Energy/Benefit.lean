module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Definition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A prediction maximizes the quadratic utility even against
decisions of a larger prescribed bound. The residual is orthogonal
to every bounded observable of the finite angle record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy

open MeasureTheory ProbabilityTheory StatisticalMechanics
open LayerBridge.Exterior (read continuous_read)
open Stress.Fixed.Gap.Report (Test)
open scoped ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {μ : Measure Ω} [IsFiniteMeasure μ] {L S : Finset Site}
    {f g q : Ω → ℝ} {A B : ℝ}

theorem pair (μ : Measure Ω) [IsFiniteMeasure μ]
    (hf : Test f A) (hq : Test q B) (hl : DependsOn q (L : Set Site)) :
    (∫ σ, f σ * q σ ∂μ) = ∫ σ, predict μ L f σ * q σ ∂μ := by
  rw [← predict_integral μ L ((hf.mul hq).integrable μ)]
  refine integral_congr_ae ?_
  filter_upwards [support μ L] with σ hσ
  unfold predict
  rw [← integral_mul_const]
  exact integral_congr_ae (hσ.mono fun τ he => congrArg (f τ * ·) (hl he).symm)

theorem pair_self (μ : Measure Ω) [IsFiniteMeasure μ] (L : Finset Site)
    (hf : Test f A) :
    (∫ σ, f σ * predict μ L f σ ∂μ) = benefit μ L f := by
  rw [pair μ hf (predict_test μ L hf) (predict_local μ L _),benefit]
  simp only [sq]

theorem utility_expand (μ : Measure Ω) [IsFiniteMeasure μ] (hf : Test f A) (hq : Test q B) :
    utility μ f q = 2 * (∫ σ, f σ*q σ ∂μ) - ∫ σ, q σ*q σ ∂μ := by
  unfold utility
  simp only [mul_assoc,sq]
  rw [integral_sub ((hf.mul hq).integrable μ |>.const_mul 2)
    ((hq.mul hq).integrable μ),integral_const_mul]

theorem utility_self (μ : Measure Ω) [IsFiniteMeasure μ] (L : Finset Site)
    (hf : Test f A) :
    utility μ f (predict μ L f) = benefit μ L f := by
  rw [utility_expand μ hf (predict_test μ L hf),pair_self μ L hf,benefit]
  simp only [sq]
  ring

theorem best (μ : Measure Ω) [IsFiniteMeasure μ]
    (hf : Test f A) (hq : Test q B) (hl : DependsOn q (L : Set Site)) :
    utility μ f q ≤ benefit μ L f := by
  have hp := predict_test μ L hf
  rw [utility_expand μ hf hq,pair μ hf hq hl,← utility_expand μ hp hq]
  unfold utility benefit
  simp only [mul_assoc,sq]
  exact integral_mono ((((hp.mul hq).integrable μ).const_mul 2).sub'
    ((hq.mul hq).integrable μ)) ((hp.mul hp).integrable μ)
      (fun σ => by dsimp only; nlinarith only [sq_nonneg (predict μ L f σ - q σ)])

theorem mono (μ : Measure Ω) [IsFiniteMeasure μ] (hf : Test f A) (h : L ⊆ S) :
    benefit μ L f ≤ benefit μ S f := by
  rw [← utility_self μ L hf]
  exact best μ hf (predict_test μ L hf)
    ((predict_local μ L f).mono (Finset.coe_subset.mpr h))

theorem benefit_nonneg (μ : Measure Ω) [IsFiniteMeasure μ] (L : Finset Site) (f : Ω → ℝ) :
    0 ≤ benefit μ L f := integral_nonneg fun _ => sq_nonneg _

theorem benefit_le (μ : Measure Ω) [IsFiniteMeasure μ] (L : Finset Site) (hf : Test f 1) :
    benefit μ L f ≤ μ.real Set.univ := by
  have hp := predict_test μ L hf
  unfold benefit
  simp only [sq]
  refine (integral_mono ((hp.mul hp).integrable μ) (integrable_const (1:ℝ))
    (fun σ => ?_)).trans_eq ?_
  · exact (le_abs_self _).trans ((hp.mul hp).2 σ |>.trans_eq (one_mul _))
  rw [integral_const,smul_eq_mul,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy
end
