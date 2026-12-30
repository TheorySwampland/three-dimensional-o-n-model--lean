module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Compare
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Compare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Heat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A large second moment with controlled fourth moment in the free
cube forces a positive second moment in the full state. This applies to
smooth sums at records of the second moment. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction (freeCube reverseMoment_of_twist)
open Recovery.Layer.Band (Tree.combine)
open Real (exp)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

private theorem variance_transfer (hν : IsFreeBoundaryState betaChi ν) (K : ℝ) :
    ∃ ε > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ {F : Ω → ℝ} {D : ℝ}, Supported r F → 0 < D →
      D/2 ≤ lpNorm F 2 (freeCube r).toMeasure → lpNorm F 4 (freeCube r).toMeasure ≤ K*D →
        ε*D^2 < ∫ σ, F σ^2 ∂ν.toMeasure := by
  obtain ⟨γ,c,C,hγ,_,hc,_,hr⟩ := reverseMoment_of_twist hν Current.bounded_twist
  have ht : Tendsto (fun H : ℝ => K^2 * Real.sqrt (C * exp (-(c * H^γ)))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
      ((tendsto_rpow_atTop hγ).const_mul_atTop hc)
    simpa only [Function.comp_def,mul_zero,Real.sqrt_zero] using
      ((Real.continuous_sqrt.tendsto _).comp (h.const_mul C)).const_mul (K^2)
  obtain ⟨H,hH,hsmall⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/8))).exists
  refine ⟨exp (-H)/8,by positivity,?_⟩
  filter_upwards [hr] with r hrev
  intro F D hF hD h₂ h₄
  by_contra! hh
  let μ := (freeCube r).toMeasure
  have hG : Supported r fun σ => F σ^2 := by
    obtain ⟨B,hB⟩ := hF.bounded
    refine ⟨hF.measurable.pow_const 2,⟨B^2,fun σ => ?_⟩,fun σ τ hx => by rw [hF.depends hx]⟩
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB σ) 2
  have h₁ : (∫ σ, |F σ^2| ∂ν.toMeasure) ≤ D^2/8 * exp (-H) := by
    simp only [abs_pow,sq_abs]
    exact hh.trans_eq (by ring)
  have ha := hrev.abs_le hH (by positivity : 0 < D^2/8) hG.measurable hG.depends
    (supported_integrable hG _) (supported_memLp hG _ 2) h₁
  have hb : (D/2)^2 ≤ ∫ σ, |F σ^2| ∂μ := by
    simp only [abs_pow]
    exact (pow_le_pow_left₀ (by positivity) h₂ 2).trans_eq
      (lpNorm_power hF.measurable.aestronglyMeasurable two_pos)
  have hd : Real.sqrt (∫ σ, (F σ^2)^2 ∂μ) ≤ (K*D)^2 := by
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (sq_nonneg (K*D)))
    simp only [← pow_mul]
    have he := lpNorm_power (μ := μ) hF.measurable.aestronglyMeasurable (k := 4) (by norm_num)
    simp only [Even.pow_abs (by decide : Even 4)] at he
    exact he.symm.trans_le (pow_le_pow_left₀ lpNorm_nonneg h₄ 4)
  have he := hb.trans (ha.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _))))
  have hf := mul_lt_mul_of_pos_right hsmall (show 0 < D^2 by positivity)
  linarith only [he,hf]

/-- The lower bound is independent of n. The thresholds on the cell
size and the record height may depend on n. -/
theorem blurred_lower (hν : IsFreeBoundaryState betaChi ν) (M : ℝ) :
    ∃ ε > (0:ℝ), ∀ n : ℕ, ∃ D₀ : ℝ, ∀ᶠ m : ℕ in atTop, ∀ D : ℝ, D₀ ≤ D →
      D ≤ height ν 2 (Tree.combine n m) → height ν 4 (Tree.combine n m) ≤ M*D →
      ε*D^2 < ∫ σ, blurred ν n m σ ^ 2 ∂ν.toMeasure := by
  obtain ⟨ε,hε,ht⟩ := variance_transfer hν (M+1)
  refine ⟨ε,hε,fun n => ?_⟩
  obtain ⟨C,hC,h₂⟩ := blurred_error hν n (k := 2) (by norm_num)
  obtain ⟨B,hB,h₄⟩ := blurred_error hν n (k := 4) (by norm_num)
  have hr : Tendsto (fun m => 32*(2*Tree.combine n m+1)) atTop atTop :=
    tendsto_atTop_mono (fun m => by change m ≤ _; unfold Tree.combine; omega) tendsto_id
  refine ⟨2*C+B+1,?_⟩
  filter_upwards [hr.eventually ht,h₂,h₄] with m hm h₂ h₄ D hD ha hb
  let R := Tree.combine n m
  let μ := cellLaw R
  let W := blurred ν n m
  let Y := centred ν R
  have hW := supported_blurred ν n m
  have hY := supported_centred ν R
  refine hm (F := W) (D := D) (hW.mono (by omega)) (by linarith only [hC,hB,hD]) ?_ ?_
  · have h₁ : Y = (fun σ => Y σ - W σ) + W := funext fun σ => by simp
    have h₃ := lpNorm_add_le (g := W) (supported_memLp (hY.sub hW) μ 2) (by norm_num)
    rw [← h₁] at h₃
    have h₅ : D ≤ lpNorm Y 2 μ := ha
    have h₆ : lpNorm (fun σ => Y σ - W σ) 2 μ ≤ C := h₂
    change D/2 ≤ lpNorm W 2 μ
    linarith only [h₃,h₅,h₆,hD,hB]
  · have h₁ : W = Y - fun σ => Y σ - W σ := funext fun σ => by simp
    have h₃ := lpNorm_sub_le (g := fun σ => Y σ - W σ) (supported_memLp hY μ 4) (by norm_num)
    rw [← h₁] at h₃
    have h₅ : lpNorm Y 4 μ ≤ M*D := hb
    have h₆ : lpNorm (fun σ => Y σ - W σ) 4 μ ≤ B := h₄
    change lpNorm W 4 μ ≤ (M+1)*D
    linarith only [h₃,h₅,h₆,hD,hC]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
