module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Free

/-! A fixed observation window has jointly continuous densities in
its spins and the weak configuration law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open Filter MeasureTheory StatisticalMechanics Finset
open scoped Topology
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open PhaseDiagram.XY (freeLaw freeState freeState_free aligned tendsto_freeLaw)
open Equator.Window.Ramp
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)

variable {ν : Channel.State}

theorem free_tendsto (hν : IsFreeBoundaryState betaChi ν) :
    Tendsto (fun Λ : Finset Site => volumeLaw betaChi Λ 0 aligned) atTop (𝓝 ν) := by
  have he := free_unique hν (freeState_free betaChi_pos.le)
  rw [he]
  exact tendsto_freeLaw betaChi_pos.le (fun T => eventually_ge_atTop T)

theorem free_resamples (U : Finset Site) :
    ∀ᶠ Λ : Finset Site in atTop, ResamplesWindow betaChi U (volumeLaw betaChi Λ 0 aligned) := by
  filter_upwards [eventually_ge_atTop (neighborhood U)] with Λ hΛ
  intro F
  exact integral_resample_of_interior betaChi hΛ 0 aligned (observe F)

theorem continuous_actual_joint (U : Finset Site) :
    Continuous (fun p : Channel.State × Channel.Field => Budget.actual p.1 U p.2) :=
  (((windowDensity 2 U).continuous.comp (continuous_const.prodMk continuous_fst)).eval
    ((continuous_read U).comp continuous_snd))

theorem continuous_fiberIntegral {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace B] [MeasurableSpace B] [OpensMeasurableSpace B] (μ : Measure B)
    [IsProbabilityMeasure μ] {F : A × B → ℝ} (hF : Continuous F) :
    Continuous (fun a => ∫ b, F (a,b) ∂μ) := by
  let G : C(A,C(B,ℝ)) := ContinuousMap.curry ⟨F,hF⟩
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := tendsto_iff_norm_sub_tendsto_zero.mp (G.continuous.tendsto a)
  refine squeeze_zero (fun a' => norm_nonneg _) (fun a' => ?_) h
  have he : (∫ b, F (a',b) ∂μ) - (∫ b, F (a,b) ∂μ) = ∫ b, (G a' - G a) b ∂μ := by
    change (∫ b, G a' b ∂μ) - (∫ b, G a b ∂μ) = _
    exact (integral_sub ((G a').continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((G a).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))).symm
  rw [he]
  simpa only [probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall (G a' - G a).norm_coe_le_norm))

theorem continuous_white_density (X : ℝ) (U J : Finset Site) (D : Finset White.Tag) :
    Continuous (fun p : Channel.State × White.Sample => White.density p.1 X U J D p.2) := by
  let W (p : Channel.State × White.Sample) (η : Pattern 2 (U \ J)) :=
    White.weight p.1 X U D (White.fill (U \ J) (p.2,η))
  have hfill : Continuous fun p : (Channel.State × White.Sample) × Pattern 2 (U \ J) =>
      White.fill (U \ J) (p.1.2,p.2) :=
    ((continuous_fillRegion (U \ J)).comp
      ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have hw : Continuous W.uncurry :=
    ((continuous_actual_joint U).comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp hfill))).mul
      ((continuous_finsetSum _ (fun j _ => White.continuous_entry X j)).comp hfill).rexp
  exact continuous_fiberIntegral (reference 2 (U \ J)) hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
