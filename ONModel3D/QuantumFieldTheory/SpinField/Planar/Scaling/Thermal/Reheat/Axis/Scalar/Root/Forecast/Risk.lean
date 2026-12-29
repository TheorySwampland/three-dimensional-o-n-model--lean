module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Finite
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded panel prediction converts a witnessed residual correlation
into a single uniform decrease of the square loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast

open MeasureTheory StatisticalMechanics
open Infrared.Panel (Predicts)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction
open Posterior (clip_error_sq clip_test)

local notation "Ω" => SpinConfiguration 2

variable (μ : ProbabilityMeasure Ω)

private theorem int_test {R Z : Ω → ℝ} (hR : Continuous R) (hZ : Test Z 1) :
    Integrable (fun σ => R σ * Z σ) μ.toMeasure :=
  (hR.integrable_of_hasCompactSupport (.of_compactSpace _)).mul_bdd
    hZ.1.aestronglyMeasurable (c := 1) (ae_of_all _ fun σ =>
      (Real.norm_eq_abs _).le.trans (hZ.2 σ))

private theorem clip_pair_error {R Z : Ω → ℝ} {M : ℝ} (hR : Continuous R)
    (hZ : Test Z 1) (hM : 0 < M) :
    |(∫ σ, R σ * Z σ ∂μ.toMeasure) - ∫ σ, Trim.clip M (R σ) * Z σ ∂μ.toMeasure| ≤
      (∫ σ, (R σ)^2 ∂μ.toMeasure) / M := by
  have hc : Continuous (fun σ => Trim.clip M (R σ)) :=
    continuous_const.min (continuous_const.max hR)
  have h₁ := int_test μ hR hZ
  have h₂ := int_test μ hc hZ
  have h₃ : Integrable (fun σ => (R σ)^2 / M) μ.toMeasure :=
    ((hR.pow 2).div_const M).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_sub h₁ h₂]
  calc
    _ ≤ ∫ σ, |R σ * Z σ - Trim.clip M (R σ) * Z σ| ∂μ.toMeasure :=
      abs_integral_le_integral_abs
    _ ≤ ∫ σ, (R σ)^2 / M ∂μ.toMeasure := by
      refine integral_mono (h₁.sub h₂).abs h₃ fun σ => ?_
      rw [← sub_mul,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hZ.2 σ)).trans (clip_error_sq hM (R σ))
    _ = _ := integral_div _ _

private theorem improve {R W : Ω → ℝ} {ε : ℝ} (hR : Continuous R) (hW : Test W 1)
    (hε : 0 < ε) (hc : ε/2 ≤ ∫ σ, R σ * W σ ∂μ.toMeasure) :
    (∫ σ, (R σ - (ε/2) * W σ)^2 ∂μ.toMeasure) ≤
      (∫ σ, (R σ)^2 ∂μ.toMeasure) - ε^2/4 := by
  have iR : Integrable (fun σ => (R σ)^2) μ.toMeasure :=
    (hR.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have iW : Integrable (fun σ => (W σ)^2) μ.toMeasure := by
    simpa only [pow_two] using (hW.mul hW).integrable μ.toMeasure
  have iRW := int_test μ hR hW
  have hW₂ : (∫ σ, (W σ)^2 ∂μ.toMeasure) ≤ 1 := by
    refine (integral_mono iW (integrable_const (1 : ℝ)) fun σ => ?_).trans_eq (by simp)
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hW.2 σ) 2
  calc
    _ = ∫ σ, (R σ)^2 - ε * (R σ * W σ) + (ε^2/4) * (W σ)^2 ∂μ.toMeasure :=
      integral_congr_ae (ae_of_all _ fun σ => by dsimp only; ring)
    _ = (∫ σ, (R σ)^2 ∂μ.toMeasure) - ε * (∫ σ, R σ * W σ ∂μ.toMeasure) +
        (ε^2/4) * ∫ σ, (W σ)^2 ∂μ.toMeasure := by
      erw [integral_add (iR.sub (iRW.const_mul ε)) (iW.const_mul (ε^2/4)),
        integral_sub iR (iRW.const_mul ε),integral_const_mul,integral_const_mul]
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left hc hε.le,
        mul_le_mul_of_nonneg_left hW₂ (show 0 ≤ ε^2/4 by positivity)]

theorem risk_step {T B : Finset Site} {N : ℕ} {W : Fin N → Ω → ℝ}
    {X f Z : Ω → ℝ} {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε)
    (hX : Continuous X) (hf : Continuous f) (hXT : DependsOn X (T : Set Site))
    (hfT : DependsOn f (T : Set Site))
    (hR : (∫ σ, (X σ - f σ)^2 ∂μ.toMeasure) ≤ D^2)
    (hZ : Test Z 1) (hZB : DependsOn Z (B : Set Site))
    (hCorr : ε < |∫ σ, (X σ - f σ) * Z σ ∂μ.toMeasure|)
    (H : Predicts μ W T B (ε^2 / (64 * D^2))) (hW : ∀ j, Test (W j) 1) :
    ∃ (j : Fin N) (s : ℝ), s ∈ ({-1,1} : Finset ℝ) ∧
      (∫ σ, (X σ - (f σ + s * (ε/2) * W j σ))^2 ∂μ.toMeasure) ≤
        (∫ σ, (X σ - f σ)^2 ∂μ.toMeasure) - ε^2/4 := by
  let R (σ : Ω) := X σ - f σ
  let M := 8*D^2/ε
  have hM : 0 < M := by dsimp [M]; positivity
  let U (σ : Ω) := Trim.clip M (R σ) / M
  have hRc : Continuous R := hX.sub hf
  have hUc : Continuous U := (continuous_const.min (continuous_const.max hRc)).div_const M
  have hU : Test U 1 := by
    refine ⟨hUc.measurable,fun σ => ?_⟩
    change |Trim.clip M (R σ) / M| ≤ 1
    rw [abs_div,abs_of_pos hM,div_le_one hM]
    exact (clip_test hM.le).2 (R σ)
  have hUT : DependsOn U (T : Set Site) := by
    intro σ τ h
    change Trim.clip M (X σ - f σ) / M = Trim.clip M (X τ - f τ) / M
    rw [hXT h,hfT h]
  obtain ⟨j,hj⟩ := H Z hZ hZB
  have hp := hj U hU hUT
  simp only [U,div_mul_eq_mul_div,integral_div] at hp
  rw [← sub_div,abs_div,abs_of_pos hM,div_le_iff₀ hM] at hp
  have hscale : ε^2 / (64 * D^2) * M = ε/8 := by
    dsimp [M]
    field_simp [hD.ne',hε.ne']
    ring
  rw [hscale] at hp
  have htail : (∫ σ, (R σ)^2 ∂μ.toMeasure) / M ≤ ε/8 := by
    refine (div_le_div_of_nonneg_right hR hM.le).trans_eq ?_
    dsimp [M]
    field_simp [hD.ne',hε.ne']
  have hs₁ := (clip_pair_error μ hRc hZ hM).trans htail
  have hs₂ := (clip_pair_error μ hRc (hW j) hM).trans htail
  let P := ∫ σ, R σ * Z σ ∂μ.toMeasure
  let Q := ∫ σ, R σ * W j σ ∂μ.toMeasure
  let p := ∫ σ, Trim.clip M (R σ) * Z σ ∂μ.toMeasure
  let q := ∫ σ, Trim.clip M (R σ) * W j σ ∂μ.toMeasure
  have hdiff : |P-Q| ≤ 3*ε/8 := by
    have h₁ : |P-p| ≤ ε/8 := hs₁
    have h₂ : |p-q| ≤ ε/8 := hp
    have h₃ : |q-Q| ≤ ε/8 := by rw [abs_sub_comm]; exact hs₂
    linarith only [abs_sub_le P p Q,abs_sub_le p q Q,h₁,h₂,h₃]
  have hQ : ε/2 ≤ |Q| := by
    have ht : |P| ≤ |P-Q| + |Q| := by simpa only [sub_zero] using abs_sub_le P Q 0
    have hP : ε < |P| := hCorr
    linarith only [ht,hP,hdiff,hε]
  have hs : ∃ s : ℝ, s ∈ ({-1,1} : Finset ℝ) ∧ Test (fun σ => s * W j σ) 1 ∧
      ε/2 ≤ ∫ σ, R σ * (s * W j σ) ∂μ.toMeasure := by
    by_cases hq : 0 ≤ Q
    · refine ⟨1,by simp,?_,?_⟩
      · simpa only [one_mul] using hW j
      · rw [abs_of_nonneg hq] at hQ
        simpa only [one_mul,Q] using hQ
    · refine ⟨-1,by simp,?_,?_⟩
      · simpa only [neg_one_mul] using (hW j).neg
      · rw [abs_of_nonpos (le_of_not_ge hq)] at hQ
        simpa only [neg_one_mul,mul_neg,integral_neg,Q] using hQ
  obtain ⟨s,hs,hWs,hRW⟩ := hs
  refine ⟨j,s,hs,?_⟩
  have he (σ : Ω) : X σ - (f σ + s * (ε/2) * W j σ) = R σ - (ε/2) * (s * W j σ) := by
    dsimp only [R]
    ring
  simp only [he]
  exact improve μ hRc hWs hε hRW

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast
end
