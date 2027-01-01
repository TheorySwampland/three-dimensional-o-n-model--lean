module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Leading
import Mathlib.Tactic.Linarith

/-! The integrable error over the shrinking discrepancy vanishes as well. This comparison is local at a fixed leg and applies to scalar tests of arbitrary jet order. -/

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

theorem ordinary (x : Vector) {δ : ℝ} (hd : 0 < δ) (hf : IntegrableOn f (puncture δ)) :
    Vanishes x f := by
  have small (R : ℝ) (hR : 0 < R) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), shifted x t ⊆ puncture R := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_pos : (0:ℝ) < 1)),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < R / 3 from div_pos hR (by norm_num)))] with t ht h1 ht' z hz
    have hp : 0 < t := ht
    have hu : t < 1 := h1
    have hb := shifted_band hp hu.le hz
    have h₀ := band_ne (mul_pos hp (by norm_num)) hb.1
    have hr := hb.2
    rw [sub_zero] at hr
    have hm : t < R / 3 := ht'
    exact ⟨norm_pos_iff.mpr h₀,(norm_le_radius z).trans_lt (by linarith)⟩
  have he : ∀ᵐ z : Vector, ∀ᶠ t in 𝓝[>] (0:ℝ), z ∉ shifted x t := by
    refine .of_forall fun z => ?_
    by_cases hz : z = 0
    · filter_upwards [small δ hd] with t ht
      exact fun h => (norm_pos_iff.mp (ht h).1) hz
    filter_upwards [small _ (norm_pos_iff.mpr hz)] with t ht
    exact fun h => lt_irrefl _ (ht h).2
  refine ⟨(small δ hd).mono fun _ h => hf.mono_set h,?_⟩
  refine (shrinking (shifted x) (measurable_shifted x) he
    (hf.integrable_indicator (puncture_measurable _))).congr' ?_
  filter_upwards [small δ hd] with t ht
  exact setIntegral_congr_fun (measurable_shifted x t) fun _ hz =>
    congrArg norm (Set.indicator_of_mem (ht hz) _)

theorem Vanishes.add (hf : Vanishes x f) (hg : Vanishes x g) : Vanishes x (f+g) := by
  have h := hf.1.and hg.1
  refine ⟨h.mono (fun _ ht => ht.1.add ht.2),?_⟩
  have ht := hf.2.add hg.2
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
  filter_upwards [h] with t ht
  rw [← integral_add ht.1.norm ht.2.norm]
  exact integral_mono (ht.1.add ht.2).norm (ht.1.norm.add ht.2.norm) (fun z => norm_add_le _ _)

structure Negligible (x : Vector) (f : Vector → ℝ) : Prop where
  integrable : ∀ᶠ t in 𝓝[>] (0:ℝ), IntegrableOn f (mismatch x t)
  limit : Tendsto (fun t => ∫ y in mismatch x t, ‖f y‖) (𝓝[>] (0:ℝ)) (𝓝 0)

theorem negligible (h : Vanishes x (fun z => f (x+z))) : Negligible x f := by
  constructor
  · filter_upwards [h.1] with t ht
    have hu := (ht.integrable_indicator (measurable_shifted x t)).comp_add_left (-x)
    refine (integrable_indicator_iff (measurable_mismatch x t)).mp ?_
    convert hu using 1
    funext y
    simp [Set.indicator,shifted]
  refine h.2.congr fun t => ?_
  rw [← integral_indicator (measurable_shifted x t),← integral_indicator (measurable_mismatch x t)]
  exact integral_add_left_eq_self ((mismatch x t).indicator (fun y => ‖f y‖)) x

theorem contact (x : Vector) (hc : ∀ z ≠ 0, ContinuousAt g z)
    (hg : ∀ t : ℝ, 0 < t → ∀ z ≠ 0, t^3 * g (t • z) = g z)
    (hr : ∃ δ > 0, IntegrableOn (fun z => f (x+z)-g z) (puncture δ)) :
    Negligible x f := by
  obtain ⟨δ,hd,hr⟩ := hr
  apply negligible
  have h := (ordinary x hd hr).add (leading x hc hg)
  exact (show (fun z => f (x+z)-g z) + g = (fun z => f (x+z)) from
    funext fun _ => sub_add_cancel _ _) ▸ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
