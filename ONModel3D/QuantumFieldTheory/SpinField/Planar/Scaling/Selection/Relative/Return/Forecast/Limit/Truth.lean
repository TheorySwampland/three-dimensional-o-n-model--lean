module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Limit.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local

/-! With empty Gaussian and magnetic panels, the forecast is a
continuous version of the conditional expectation on the pinned spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open MeasureTheory StatisticalMechanics Finset
open Equator.Window.Ramp Equator.Window.Ramp.Budget.Trial
open Equator.Window.Bridge.Relative (forecast)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open Stress.Fixed.Construction.Posterior.Precision (abs_mean)
open NonGaussian (betaChi)

variable {ν : Channel.State} {U J : Finset Site} {X : ℝ} {f : Channel.Field → ℝ}

def truthForecast (ν : Channel.State) (X : ℝ) (U J : Finset Site)
    (f : Channel.Field → ℝ) (σ : Channel.Field) : ℝ :=
  forecast ν X U J ∅ ∅ f ((σ,0),fun _ _ => false)

theorem continuous_truthForecast (X : ℝ) (U J : Finset Site) (hf : Continuous f) :
    Continuous (fun p : Channel.State × Channel.Field => truthForecast p.1 X U J f p.2) := by
  let W (p : Channel.State × Channel.Field) (η : Pattern 2 (U \ J)) :=
    Budget.actual p.1 U (fillRegion (U \ J) p.2 η) * f (fillRegion (U \ J) p.2 η)
  have hi : Continuous fun p : (Channel.State × Channel.Field) × Pattern 2 (U \ J) =>
      fillRegion (U \ J) p.1.2 p.2 :=
    (continuous_fillRegion _).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hw : Continuous W.uncurry :=
    ((continuous_actual_joint U).comp ((continuous_fst.comp continuous_fst).prodMk hi)).mul (hf.comp hi)
  have hd := (continuous_white_density X U J ∅).comp
    (continuous_fst.prodMk (continuous_snd.prodMk (continuous_const (y := (0 : White.Tag → Channel.Vector)))))
  refine ((continuous_fiberIntegral (reference 2 (U \ J)) hw).div hd fun _ =>
    (White.density_pos ..).ne').congr ?_
  intro p
  let q : Magnetic.Sample := ((p.2,0),fun _ _ => false)
  have hm : (∫ η, W p η ∂reference 2 (U \ J)) = Magnetic.mass p.1 X U J ∅ ∅ q f := by
    simp only [W,Magnetic.mass,Directional.prior,Magnetic.weight,Magnetic.factor,prod_empty,
      White.weight,sum_empty,Real.exp_zero,mul_one,q]
  change (∫ η, W p η ∂reference 2 (U \ J)) / White.density p.1 X U J ∅ q.1 = _
  have he : Magnetic.density p.1 X U J ∅ ∅ q = White.density p.1 X U J ∅ q.1 := by
    simp only [Magnetic.density,Magnetic.weight,Magnetic.factor,prod_empty,mul_one,
      Magnetic.fill,White.density]
  rw [hm,Magnetic.mass_average _ _ _ _ _ _ _ hf.measurable,
    he,mul_div_cancel_left₀ _ (White.density_pos ..).ne']
  rfl

theorem truthForecast_sample (hf : Measurable f) (hl : DependsOn f (U : Set Site))
    (p : Magnetic.Sample) :
    forecast ν X U J ∅ ∅ f p = truthForecast ν X U J f p.1.1 :=
  Equator.Window.Bridge.Relative.forecast_on ν X J (by simp) (by simp) hf hl _ _
    (fun _ _ => rfl) (by simp) (by simp)

theorem integral_true_sample (ν : Channel.State) (X : ℝ)
    {f : Channel.Field → ℝ} (hf : Measurable f) :
    (∫ p, f p.1.1 ∂Magnetic.law ν X ∅) = ∫ σ, f σ ∂ν.toMeasure :=
  (old_average ν X (hf.comp measurable_fst)).trans (White.spin_integral X ν hf)

theorem truthForecast_ae (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U)
    (hf : Continuous f) (hl : DependsOn f (U : Set Site)) (hb : ∀ σ, |f σ| ≤ 1) :
    truthForecast ν X U J f =ᵐ[ν.toMeasure]
      ν.toMeasure[f | Recovery.Cell.information (J : Set Site)] := by
  rw [Recovery.Cell.information_eq]
  let F := truthForecast ν X U J f
  have hFmeas : Measurable F :=
    (Equator.Window.Bridge.Relative.measurable_forecast ν X U J ∅ ∅ hf.measurable).comp
      ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have hFi : Integrable F ν.toMeasure := by
    refine Integrable.of_bound hFmeas.aestronglyMeasurable 1 (.of_forall fun σ => ?_)
    change |forecast ν X U J ∅ ∅ f ((σ,0),fun _ _ => false)| ≤ 1
    exact abs_mean _ hb
  have hF : DependsOn F (J : Set Site) := by
    intro σ τ h
    exact Equator.Window.Bridge.Relative.forecast_on ν X J (by simp) (by simp)
      hf.measurable hl _ _ (fun i hi => h i hi) (by simp) (by simp)
  have hread := CenterPlane.measurable_observed hFmeas hF
  refine ae_eq_condExp_of_forall_setIntegral_eq (CenterPlane.observed_le 2 _)
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun _ _ _ => hFi.integrableOn)
    (fun s hs _ => ?_) hread.stronglyMeasurable.aestronglyMeasurable
  let e : Channel.Field → ℝ := s.indicator (fun _ => 1)
  have he : Measurable e := measurable_const.indicator hs.1
  let m (p : Magnetic.Sample) := e p.1.1
  have hm : Bounded m := by
    refine ⟨he.comp measurable_fst.fst,1,fun p => ?_⟩
    by_cases h : p.1.1 ∈ s <;> simp [m,e,h]
  have ho : Magnetic.On J ∅ ∅ m := by
    intro p q h _ _
    have h' := hs.2 p.1.1 q.1.1 (fun i hi => h i hi)
    by_cases hp : p.1.1 ∈ s
    · simp [m,e,hp,h'.mp hp]
    · simp [m,e,hp,mt h'.mpr hp]
  have h := project (X := X) hν hj (by simp) hf.measurable hl hb hm ho
  simp_rw [truthForecast_sample hf.measurable hl] at h
  change (∫ p, e p.1.1 * f p.1.1 ∂Magnetic.law ν X ∅) =
    (∫ p, e p.1.1 * F p.1.1 ∂Magnetic.law ν X ∅) at h
  rw [integral_true_sample ν X (f := fun σ => e σ * f σ) (he.mul hf.measurable),
    integral_true_sample ν X (f := fun σ => e σ * F σ) (he.mul hFmeas)] at h
  have heq (g : Channel.Field → ℝ) : (fun σ => e σ * g σ) = s.indicator g := by
    funext σ
    by_cases hs : σ ∈ s <;> simp [e,hs]
  rw [heq f,heq F,integral_indicator hs.1,integral_indicator hs.1] at h
  exact h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
