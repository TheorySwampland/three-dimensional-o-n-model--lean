module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Limit.Truth

/-! The finite-graph residual covariance tends to the conditional
covariance of the limiting free state on the same pinned sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open Filter MeasureTheory StatisticalMechanics Finset
open scoped Topology
open Equator.Window
open Equator.Window.Ramp Equator.Window.Ramp.Budget.Trial
open Equator.Window.Bridge (Layout panel tags)
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open PhaseDiagram.XY (aligned)
open Recovery.Cell (information)
open Thermal.Infrared.Panel.White.Bridge.Limit (empty)

variable {ν : Channel.State} {U J : Finset Site} {X : ℝ} {f g : Channel.Field → ℝ}

def residualCovariance (ν : Channel.State) (J : Finset Site) (f g : Channel.Field → ℝ) : ℝ :=
  (∫ σ, f σ * g σ ∂ν.toMeasure) -
    ∫ σ, ν.toMeasure[f | information (J : Set Site)] σ *
      ν.toMeasure[g | information (J : Set Site)] σ ∂ν.toMeasure

private theorem forecast_pair (ν : Channel.State) (X : ℝ) (U J : Finset Site)
    (hf : Continuous f) (hfu : DependsOn f (U : Set Site))
    (hg : Continuous g) (hgu : DependsOn g (U : Set Site)) :
    (∫ p, Bridge.Relative.forecast ν X U J ∅ ∅ f p * Bridge.Relative.forecast ν X U J ∅ ∅ g p
       ∂Magnetic.law ν X ∅) =
    ∫ σ, truthForecast ν X U J f σ * truthForecast ν X U J g σ ∂ν.toMeasure := by
  simp_rw [truthForecast_sample hf.measurable hfu,truthForecast_sample hg.measurable hgu]
  exact integral_true_sample ν X
    (((continuous_truthForecast X U J hf).mul (continuous_truthForecast X U J hg)).comp
      (continuous_const.prodMk continuous_id)).measurable

private theorem bare_truth {Λ : Finset Site}
    (hμ : ResamplesWindow betaChi U (volumeLaw betaChi Λ 0 aligned))
    (hu : U ⊆ Λ) (hj : J ⊆ U)
    (hf : Continuous f) (hfu : DependsOn f (U : Set Site)) (hfb : ∀ σ, |f σ| ≤ 1)
    (hg : Continuous g) (hgu : DependsOn g (U : Set Site)) (hgb : ∀ σ, |g σ| ≤ 1) :
    let μ := volumeLaw betaChi Λ 0 aligned
    bare Λ J X f g = (∫ σ, f σ * g σ ∂μ.toMeasure) -
      ∫ σ, truthForecast μ X U J f σ * truthForecast μ X U J g σ ∂μ.toMeasure := by
  let l : Layout (panel empty X (empty_subset Λ)) X ∅ := by
    have h := Layout.of_panel empty X (empty_subset Λ)
    rwa [show tags empty = ∅ by simp [tags,empty]] at h
  dsimp only
  rw [bare,compare l aligned hμ hu hj (by simp) hf hfb hfu hg hgb hgu,
    integral_true_sample _ _ (f := fun σ => f σ * g σ) (hf.measurable.mul hg.measurable),
    forecast_pair _ _ _ _ hf hfu hg hgu]

theorem tendsto_bare_unit (hν : IsFreeBoundaryState betaChi ν) (hj : J ⊆ U)
    (hf : Continuous f) (hfu : DependsOn f (U : Set Site)) (hfb : ∀ σ, |f σ| ≤ 1)
    (hg : Continuous g) (hgu : DependsOn g (U : Set Site)) (hgb : ∀ σ, |g σ| ≤ 1) :
    Tendsto (fun Λ : Finset Site => bare Λ J X f g) atTop (𝓝 (residualCovariance ν J f g)) := by
  let μ (Λ : Finset Site) := volumeLaw betaChi Λ 0 aligned
  have ht : Tendsto μ atTop (𝓝 ν) := free_tendsto hν
  have h₁ := ((ProbabilityMeasure.continuous_integral_continuousMap
    (⟨fun σ => f σ * g σ,hf.mul hg⟩ : C(Channel.Field,ℝ))).tendsto ν).comp ht
  let H : C(Channel.State × Channel.Field,ℝ) :=
    ⟨fun q => truthForecast q.1 X U J f q.2 * truthForecast q.1 X U J g q.2,
      (continuous_truthForecast X U J hf).mul (continuous_truthForecast X U J hg)⟩
  have h₂ := tendsto_integral_joint ht ht H
  have he : ResamplesWindow betaChi U ν := resamplesWindow_of_gibbs (free_isGibbs hν) U
  have hf' := truthForecast_ae (X := X) he hj hf hfu hfb
  have hg' := truthForecast_ae (X := X) he hj hg hgu hgb
  have h₃ : (∫ σ, H (ν,σ) ∂ν.toMeasure) =
      ∫ σ, ν.toMeasure[f | information (J : Set Site)] σ *
        ν.toMeasure[g | information (J : Set Site)] σ ∂ν.toMeasure :=
    integral_congr_ae (hf'.mul hg')
  rw [h₃] at h₂
  apply (h₁.sub h₂).congr'
  filter_upwards [free_resamples U,eventually_ge_atTop U] with Λ hμ hU
  exact (bare_truth hμ hU hj hf hfu hfb hg hgu hgb).symm

private theorem bare_scale (Λ J : Finset Site) (X a b : ℝ)
    (f g : Channel.Field → ℝ) :
    bare Λ J X (fun σ => a * f σ) (fun σ => b * g σ) = (a*b) * bare Λ J X f g := by
  unfold bare Flow.energy
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [Flow.connected,Bridge.Channel.value,Bridge.Channel.forecast,localize,Function.comp_apply]
  have hm (x y : ℝ) : (a*x)*(b*y) = (a*b)*(x*y) := by ring
  simp_rw [hm,integral_const_mul]
  ring

private theorem covariance_scale (ν : Channel.State) (J : Finset Site) (a b : ℝ)
    (f g : Channel.Field → ℝ) :
    residualCovariance ν J (fun σ => a * f σ) (fun σ => b * g σ) =
      (a*b) * residualCovariance ν J f g := by
  have hf := condExp_smul (μ := ν.toMeasure) a f (information (J : Set Site))
  have hg := condExp_smul (μ := ν.toMeasure) b g (information (J : Set Site))
  have he := hf.mul hg
  change (fun σ => ν.toMeasure[(fun x => a*f x) | information (J : Set Site)] σ *
      ν.toMeasure[(fun x => b*g x) | information (J : Set Site)] σ) =ᵐ[ν.toMeasure]
    (fun σ => (a*ν.toMeasure[f | information (J : Set Site)] σ) *
      (b*ν.toMeasure[g | information (J : Set Site)] σ)) at he
  unfold residualCovariance
  rw [integral_congr_ae he]
  have hm (x y : ℝ) : (a*x)*(b*y) = (a*b)*(x*y) := by ring
  simp_rw [hm,integral_const_mul]
  ring

open Stress.Fixed.Construction.Posterior.Precision (compact_bound)

theorem tendsto_bare (hν : IsFreeBoundaryState betaChi ν) (hj : J ⊆ U)
    (hf : Continuous f) (hfu : DependsOn f (U : Set Site))
    (hg : Continuous g) (hgu : DependsOn g (U : Set Site)) :
    Tendsto (fun Λ : Finset Site => bare Λ J X f g) atTop (𝓝 (residualCovariance ν J f g)) := by
  obtain ⟨a,ha⟩ := compact_bound hf
  obtain ⟨b,hb⟩ := compact_bound hg
  let A := max 1 a
  let B := max 1 b
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left ..)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  let F (σ : Channel.Field) := A⁻¹ * f σ
  let G (σ : Channel.Field) := B⁻¹ * g σ
  have hF (σ : Channel.Field) : |F σ| ≤ 1 := by
    change |A⁻¹ * f σ| ≤ 1
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hA.le),inv_mul_le_iff₀ hA,mul_one]
    exact (ha σ).trans (le_max_right ..)
  have hG (σ : Channel.Field) : |G σ| ≤ 1 := by
    change |B⁻¹ * g σ| ≤ 1
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hB.le),inv_mul_le_iff₀ hB,mul_one]
    exact (hb σ).trans (le_max_right ..)
  have eF : (fun σ => A * F σ) = f := by
    funext σ
    simp only [F,← mul_assoc,mul_inv_cancel₀ hA.ne',one_mul]
  have eG : (fun σ => B * G σ) = g := by
    funext σ
    simp only [G,← mul_assoc,mul_inv_cancel₀ hB.ne',one_mul]
  have h := (tendsto_bare_unit (X := X) hν hj
    (hf.const_mul A⁻¹) (fun _ _ h => congrArg (A⁻¹ * ·) (hfu h)) hF
    (hg.const_mul B⁻¹) (fun _ _ h => congrArg (B⁻¹ * ·) (hgu h)) hG).const_mul (A*B)
  change Tendsto (fun Λ => (A*B) * bare Λ J X F G) atTop
    (𝓝 ((A*B)*residualCovariance ν J F G)) at h
  rw [← covariance_scale,eF,eG] at h
  refine h.congr' (.of_forall fun Λ => ?_)
  rw [← bare_scale,eF,eG]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
