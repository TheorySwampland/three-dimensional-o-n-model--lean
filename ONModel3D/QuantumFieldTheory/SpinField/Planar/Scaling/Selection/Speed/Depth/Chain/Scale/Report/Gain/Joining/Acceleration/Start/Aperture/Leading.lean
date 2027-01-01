module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Dilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! After rescaling, the discrepancy of the two hard holes has vanishing integral against any continuous degree minus three principal part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical.Atlas (chart north unit unit_pos unit_le pole_dist chart_dist)
open Selection.Letter.Period.Magnetic.Insertion (band band_measurable)
local notation "ρ" => QFTInfra.Foundation.radius
open Stress.Geometry (continuous_radius radius_smul)
open UniqueCFT.Rigidity.Profile (Vector)
open Filter MeasureTheory
open scoped Classical Topology

variable {x y : Vector} {t : ℝ}

open Selection.Letter.Period.Magnetic.Insertion (band_integrable puncture puncture_measurable)
open Selection.Letter.Period.Magnetic.Insertion.Weak (ae_radius)
open UniqueCFT.Rigidity.Ward (integral_shift_scale)
open Current.Multiple (norm_le_radius)

variable {f g : Vector → ℝ}

theorem shrinking (E : ℝ → Set Vector) (he : ∀ t, MeasurableSet (E t))
    (hv : ∀ᵐ z : Vector, ∀ᶠ t in 𝓝[>] (0:ℝ), z ∉ E t) (hf : Integrable f) :
    Tendsto (fun t => ∫ z in E t, ‖f z‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Tendsto (fun t => ∫ z, (E t).indicator (fun z => ‖f z‖) z) (𝓝[>] (0:ℝ))
      (𝓝 (∫ _ : Vector, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖)
      (.of_forall fun t => (hf.norm.indicator (he t)).aestronglyMeasurable)
      (.of_forall fun t => .of_forall fun z => ?_) hf.norm ?_
    · by_cases hz : z ∈ E t
      · rw [Set.indicator_of_mem hz,norm_norm]
      rw [Set.indicator_of_notMem hz,norm_zero]
      exact norm_nonneg _
    filter_upwards [hv] with z hz
    exact tendsto_const_nhds.congr' (hz.mono fun _ ht => (Set.indicator_of_notMem ht _).symm)
  simp only [integral_indicator (he _),integral_zero] at h
  exact h

def Vanishes (x : Vector) (f : Vector → ℝ) : Prop :=
  (∀ᶠ t in 𝓝[>] (0:ℝ), IntegrableOn f (shifted x t)) ∧
    Tendsto (fun t => ∫ z in shifted x t, ‖f z‖) (𝓝[>] (0:ℝ)) (𝓝 0)

theorem band_ne {z : Vector} (ht : 0 < t) (hz : t ≤ ρ (z-0)) : z ≠ 0 := by
  rintro rfl
  rw [sub_zero] at hz
  simp [QFTInfra.Foundation.radius] at hz
  exact ht.not_ge hz

set_option maxHeartbeats 800000 in
theorem leading (x : Vector) (hc : ∀ z ≠ 0, ContinuousAt f z)
    (hf : ∀ t : ℝ, 0 < t → ∀ z ≠ 0, t^3 * f (t • z) = f z) : Vanishes x f := by
  let B := band 0 (1/2) 3
  let E (t : ℝ) := (fun z => t • z) ⁻¹' shifted x t
  have hE (t : ℝ) : MeasurableSet (E t) :=
    (show Continuous (fun z : Vector => t • z) from continuous_const_smul t).measurable
      (measurable_shifted x t)
  have hB : IntegrableOn f B :=
    band_integrable fun z hz _ => hc z (band_ne (by norm_num) hz)
  have ha : ∀ᵐ z : Vector, ∀ᶠ t in 𝓝[>] (0:ℝ), z ∉ E t := by
    filter_upwards [ae_radius 0 1] with z hz
    rw [sub_zero] at hz
    exact scaled_eventually x z hz
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (one_pos : (0:ℝ) < 1))] with t ht hv
    exact ⟨ht,hv⟩
  constructor
  · filter_upwards [hu] with t ht
    exact IntegrableOn.mono_set (band_integrable (fun z hz _ => hc z
      (band_ne (mul_pos ht.1 (by norm_num)) hz))) (shifted_band ht.1 ht.2)
  refine (shrinking E hE ha (hB.integrable_indicator (band_measurable ..))).congr' ?_
  filter_upwards [hu] with t ht
  symm
  rw [← integral_indicator (measurable_shifted x t),integral_shift_scale _ 0 ht.1,
    ← integral_smul,← integral_indicator (hE t)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [zero_add]
  by_cases hz : t • z ∈ shifted x t
  · have hb : z ∈ B := by
      have hh := shifted_band ht.1 ht.2 hz
      simpa only [B,band,Set.mem_ofPred_eq,sub_zero,radius_smul ht.1.le,
        mul_le_mul_iff_right₀ ht.1,mul_lt_mul_iff_right₀ ht.1] using hh
    rw [Set.indicator_of_mem hz,Set.indicator_of_mem (show z ∈ E t from hz),
      Set.indicator_of_mem hb,smul_eq_mul]
    have h₁ := hf t ht.1 z (band_ne (by norm_num) hb.1)
    simpa only [norm_mul,Real.norm_of_nonneg (pow_pos ht.1 3).le] using congrArg norm h₁
  rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem (show z ∉ E t from hz),smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
