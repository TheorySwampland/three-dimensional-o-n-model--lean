module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Face.Definition
public import ONModel3D.StatisticalMechanics.CenterPlane.Pin
public import ONModel3D.StatisticalMechanics.CenterPlane.Projection
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Free
import Mathlib.MeasureTheory.Integral.Prod

/-! For a fixed finite set the posterior is the ratio of the pinned
reading to its strictly positive marginal density. This proves convergence
of the prediction inner products in `non-gaussianity/mirror/window.md`
(5) without exchanging a growing observation set and a volume limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Face

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.CenterPlane
open StatisticalMechanics.PhaseDiagram
open scoped Topology

local notation "Config" => SpinConfiguration 2
local notation "Law" => ProbabilityMeasure (SpinConfiguration 2)

variable {β : ℝ} {ν : Law} {S : Finset Site}

private def posterior (β : ℝ) (S : Finset Site) (F : C(Config,ℝ)) (μ : Law) (σ : Config) : ℝ :=
  pin β μ S F (fun i => σ i.val) / windowDensity 2 S (β,μ) (fun i => σ i.val)

private theorem continuous_posterior (β : ℝ) (S : Finset Site) (F : C(Config,ℝ)) :
    Continuous fun p : Law × Config => posterior β S F p.1 p.2 := by
  have hc (G : C(Config,ℝ)) :
      Continuous fun p : Law × Config => pin β p.1 S G (fun i => p.2 i.val) := by
    let K : C(Pattern 2 S × Config,ℝ) :=
      ⟨_,(continuous_pin_integrand β S G).comp continuous_swap⟩
    have hh : Continuous fun p : Law × Config => fun i : ↥S => p.2 i.val :=
      continuous_pi fun i => (continuous_apply _).comp continuous_snd
    exact continuous_iff_continuousAt.mpr fun p =>
      tendsto_integral_joint (hh.tendsto p) (continuous_fst.tendsto p) K
  have hd := hc 1
  simp only [pin_one] at hd
  exact (hc F).div hd fun _ => (windowDensity_pos _ _ _).ne'

private theorem integral_pin_of_resample
    (h : ∀ H : C(Config,ℝ), (∫ σ, H σ ∂ν.toMeasure) = ∫ σ, resample β S H σ ∂ν.toMeasure)
    (F : C(Config,ℝ)) :
    (∫ σ, F σ ∂ν.toMeasure) = ∫ η, pin β ν S F η ∂reference 2 S := by
  let f (σ : Config) (η : Pattern 2 S) :=
    F (fillRegion S σ η) * conditionalDensity β S σ η
  have hc : Continuous f.uncurry := continuous_pin_integrand β S F
  rw [h F]
  refine Eq.trans ?_ (integral_integral_swap (μ := ν.toMeasure) (ν := reference 2 S)
    (f := f) (hc.integrable_of_hasCompactSupport (.of_compactSpace _)))
  apply integral_congr_ae
  filter_upwards with σ
  simp only [resample,finiteExpectation,f,conditionalDensity,← mul_div_assoc,integral_div]

private theorem conditional_posterior
    (h : ∀ H : C(Config,ℝ), (∫ σ, H σ ∂ν.toMeasure) = ∫ σ, resample β S H σ ∂ν.toMeasure)
    (F : C(Config,ℝ)) :
    ν.toMeasure[⇑F | observed 2 (S : Set Site)] =ᵐ[ν.toMeasure] posterior β S F ν := by
  have hc : Continuous (posterior β S F ν) :=
    (continuous_posterior β S F).comp (continuous_const.prodMk continuous_id)
  have hd : DependsOn (posterior β S F ν) (S : Set Site) := by
    intro σ τ he
    have hr : (fun i : ↥S => σ i.val) = fun i => τ i.val :=
      funext fun i => he i.val i.property
    rw [posterior,posterior,hr]
  let G : C(Config,ℝ) := ⟨_,hc⟩
  refine condExp_eq_of_tests (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (measurable_observed hc.measurable hd) ?_
  intro H hH
  refine (integral_pin_of_resample h (F*H)).trans
    (Eq.trans ?_ (integral_pin_of_resample h (G*H)).symm)
  apply integral_congr_ae
  filter_upwards with η
  have hh (σ : Config) : H (fillRegion S σ η) = H (fillRegion S XY.aligned η) := by
    apply hH
    intro x hx
    simp [fillRegion,show x ∈ S from hx]
  have hg (σ : Config) :
      G (fillRegion S σ η) = pin β ν S F η / windowDensity 2 S (β,ν) η := by
    change posterior β S F ν _ = _
    have he : (fun j : ↥S => fillRegion S σ η j.val) = η := by
      funext j
      simp [fillRegion]
    rw [posterior,he]
  rw [pin_apply,pin_apply]
  simp only [ContinuousMap.mul_apply,hh,hg,
    mul_right_comm _ (H (fillRegion S XY.aligned η)),integral_mul_const,integral_const_mul]
  rw [← windowDensity_apply,div_mul_cancel₀ _ (windowDensity_pos _ _ _).ne']
  rfl

/-- Weak convergence suffices once the update on the fixed observation
set is valid in the prelimit and limit laws. -/
theorem tendsto_overlap_of_resample {ι : Type*} {l : Filter ι} {u : ι → Law}
    (hu : Tendsto u l (𝓝 ν)) (hg : IsGibbsState β ν)
    (h : ∀ᶠ n in l, ∀ H : C(Config,ℝ),
      (∫ σ, H σ ∂(u n).toMeasure) = ∫ σ, resample β S H σ ∂(u n).toMeasure)
    (i : Fin 2) (x y : Site) :
    Tendsto (fun n => overlap (u n) S i x y) l (𝓝 (overlap ν S i x y)) := by
  let F : C(Config,ℝ) := ⟨_,continuous_signal i x⟩
  let G : C(Law × Config,ℝ) := ⟨fun p => posterior β S F p.1 p.2 * signal i y p.2,
    (continuous_posterior β S F).mul ((continuous_signal i y).comp continuous_snd)⟩
  have he (μ : Law)
      (hm : ∀ H : C(Config,ℝ),
        (∫ σ, H σ ∂μ.toMeasure) = ∫ σ, resample β S H σ ∂μ.toMeasure) :
      overlap μ S i x y = ∫ σ, G (μ,σ) ∂μ.toMeasure := by
    rw [overlap_eq]
    exact integral_congr_ae ((conditional_posterior hm F).mul (EventuallyEq.rfl))
  have hν (H : C(Config,ℝ)) : (∫ σ, H σ ∂ν.toMeasure) = ∫ σ, resample β S H σ ∂ν.toMeasure := by
    rw [integral_update_of_gibbs hg S (H.continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _))]
    simp only [integral_updateLaw]
  rw [he ν hν]
  exact (tendsto_integral_joint hu hu G).congr' (h.mono fun n hn => (he _ hn).symm)

/-- A free volume need only eventually contain the neighborhood of each
fixed finite set. No symmetry of the finite volume is required. -/
theorem tendsto_overlap {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}
    (hβ : 0 ≤ β) (hΩ : ∀ T : Finset Site, ∀ᶠ n in l, T ⊆ Ω n)
    (S : Finset Site) (i : Fin 2) (x y : Site) :
    Tendsto (fun n => overlap (XY.freeLaw β (Ω n)) S i x y) l
      (𝓝 (overlap (XY.freeState β) S i x y)) := by
  refine tendsto_overlap_of_resample (XY.tendsto_freeLaw hβ hΩ) (XY.freeState_gibbs β) ?_ i x y
  filter_upwards [hΩ (neighborhood S)] with n hn H
  exact integral_resample_of_interior β hn 0 XY.aligned H

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Face
end
