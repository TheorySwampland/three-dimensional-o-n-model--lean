module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Thin.Region
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! At fixed positive radius the mesh eventually places the entire
sample in its shell. The inverse covariance makes its mass vanish
as the radius decreases. Both properties pass to the finite mixture. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter
open Lower (zone short mix mass short_nonneg mix_nonneg sum_window sum_mix zone_norm
  window_mem mix_mem)
open NonGaussian.Harmonic.Spatial (point)
open Collision.Ring (factor factor_pos)
open scoped Topology

variable (q : Cycle) {Δ : ℝ}

theorem short_thin (h : 1/2 < Δ) (hu : Δ ≤ 3/4) :
    Thin q.main q.phase Prod.snd (fun p => short Δ p.1 p.2) where
  stage := q.stage_limit
  pos := Eventually.of_forall fun p => short_nonneg Δ p.1 p.2
  small := by
    have hf : Tendsto (factor Δ) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by linarith only [h] : -2 * Δ < 0)
    have ht : Tendsto (fun p => 256 / factor Δ p.1) q.phase (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((hf.mono_left q.radial_le).comp q.radius_limit)
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [phase_region q Δ] with p hp
    have hs : Ring.Profile Δ 256 p.1 (zone Δ p.1) :=
      Ring.shell_profile h hu le_rfl 0 Pole.tip_norm hp.1
    rw [Real.norm_eq_abs, mass, short, sum_window, Ring.Zone.sum]
    refine Ring.abs_avg_le_of_forall fun i hi => ?_
    have hh := hs.shape _ (hp.2 i hi)
    rw [mul_one, abs_of_nonneg hh.1]
    exact (le_div_iff₀ (factor_pos Δ hp.1)).mpr hh.2
  near := by
    intro ε hε
    filter_upwards [phase_region q Δ,
      (q.radial_zero.comp q.radius_limit).eventually_lt_const (half_pos hε)] with p hp hr i hi
    have hs : p.1 < ε / 2 := hr
    exact (zone_norm hp.1 (hp.2 i (window_mem hi))).2.trans (by linarith only [hs,hε])

theorem mix_thin (h : 1/2 < Δ) (hu : Δ ≤ 3/4) :
    Thin q.main q.spread Prod.snd (fun p => mix Δ p.1 p.2) where
  stage := q.spread_snd
  pos := Eventually.of_forall fun p => mix_nonneg Δ p.1 p.2
  small := by
    refine (q.mean_limit (F := fun r a => mass (short Δ r a)) (short_thin q h hu).small).congr
      fun p => ?_
    exact (sum_mix Δ p.1 p.2 (fun _ => 1)).symm
  near := by
    intro ε hε
    have hs := q.spread_all (P := fun r a =>
      ∀ i ∈ (short Δ r a).support, ‖point a.2 i‖ ≤ ε) ((short_thin q h hu).near ε hε)
    filter_upwards [hs] with p hp i hi
    obtain ⟨r,hr,hi⟩ := mix_mem hi
    exact hp r hr i hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
