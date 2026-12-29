module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Benefit
import Mathlib.Tactic.Linarith

/-! The increase in quadratic utility is the squared residual
on the larger observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy

open MeasureTheory ProbabilityTheory StatisticalMechanics
open LayerBridge.Exterior (read continuous_read)
open Stress.Fixed.Gap.Report (Test)
open scoped ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

def residual (μ : Measure Ω) [IsFiniteMeasure μ] (L S : Finset Site)
    (f : Ω → ℝ) (σ : Ω) := predict μ S f σ - predict μ L f σ

variable {L S : Finset Site} {f q : Ω → ℝ} {A : ℝ}

theorem difference (hf : Test f 1) (hq : Test q 1) : Test (fun σ => f σ - q σ) 2 :=
  ⟨hf.1.sub hq.1,fun σ => (abs_sub _ _).trans
    ((add_le_add (hf.2 σ) (hq.2 σ)).trans_eq (one_add_one_eq_two))⟩

variable (μ : Measure Ω) [IsFiniteMeasure μ]

theorem residual_test (L S : Finset Site) (hf : Test f 1) : Test (residual μ L S f) 2 :=
  difference (predict_test μ S hf) (predict_test μ L hf)

theorem residual_pair (h : L ⊆ S) (hf : Test f 1) (hq : Test q A)
    (hl : DependsOn q (L : Set Site)) :
    (∫ σ, residual μ L S f σ*q σ ∂μ) = 0 := by
  have hs := pair μ hf hq (hl.mono (Finset.coe_subset.mpr h))
  have he := pair μ hf hq hl
  simp only [residual,sub_mul]
  rw [integral_sub (((predict_test μ S hf).mul hq).integrable μ)
    (((predict_test μ L hf).mul hq).integrable μ),← hs,← he,sub_self]

theorem centered (h : L ⊆ S) (hf : Test f 1) :
    ∀ᵐ σ ∂μ, (∫ τ, residual μ L S f τ ∂(posterior μ L σ).toMeasure) = 0 := by
  let g := residual μ L S f
  have hg : Test g 2 := residual_test μ L S hf
  have hq := predict_test μ L hg
  have he := residual_pair μ h hf hq (predict_local μ L g)
  change (∫ σ, g σ * predict μ L g σ ∂μ) = 0 at he
  rw [pair_self μ L hg,benefit] at he
  have hi : Integrable (fun σ => predict μ L g σ ^ 2) μ := by
    simpa only [sq] using (hq.mul hq).integrable μ
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp he
  exact hz.mono fun _ h => sq_eq_zero_iff.mp h

theorem residual_square (h : L ⊆ S) (hf : Test f 1) :
    (∫ σ, residual μ L S f σ ^ 2 ∂μ) = benefit μ S f - benefit μ L f := by
  let u := predict μ S f
  let v := predict μ L f
  have hu := predict_test μ S hf
  have hv := predict_test μ L hf
  have hl := (predict_local μ L f).mono (Finset.coe_subset.mpr h)
  have ht : (∫ σ, u σ * v σ ∂μ) = benefit μ L f :=
    (pair μ hf hv hl).symm.trans (pair_self μ L hf)
  have he (σ) : residual μ L S f σ ^ 2 =
      u σ * u σ - 2 * (u σ * v σ) + v σ * v σ := by
    change (u σ - v σ)^2 = _
    ring
  have hi : Integrable (fun σ => u σ * u σ) μ := (hu.mul hu).integrable μ
  have hj : Integrable (fun σ => 2 * (u σ * v σ)) μ := ((hu.mul hv).integrable μ).const_mul 2
  have hk : Integrable (fun σ => v σ * v σ) μ := (hv.mul hv).integrable μ
  simp_rw [he]
  rw [integral_add (hi.sub' hj) hk,integral_sub hi hj,integral_const_mul,ht]
  simp only [u,v,benefit,sq]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy
end
