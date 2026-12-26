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
open Lower (short mix mass shortAt mixAt sum_window sum_mix_at zone_norm_at zone_pos_at
  window_nonneg window_mem mix_mem_at)
open NonGaussian.Harmonic.Spatial (point)
open Collision.Ring (Gauge factor_antitone homogeneous)
open scoped Topology

variable (q : Cycle) {ν : State} {z : UnitFn} {Γ : Gauge} {Δ : ℝ}

private theorem thin_of_radial (Γ : Gauge)
    (hd : ∀ {r t : ℝ}, 0 < r → r ≤ t → Γ.radial t ≤ Γ.radial r)
    (hs : Tendsto Γ.radial (𝓝[>] 0) atTop) :
    Thin q.main q.phase Prod.snd (fun p => shortAt Γ p.1 p.2) where
  stage := q.stage_limit
  pos := by
    filter_upwards [phase_region_at q Γ] with p hp
    exact window_nonneg fun i hi => inv_nonneg.mpr (zone_pos_at hp.1 (hp.2 i hi)).le
  small := by
    have hr : Tendsto (fun p : ℝ × Cloud.Stage => 4 * p.1) q.phase (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa only [Function.comp_def,id_eq,mul_zero] using
          (q.radial_zero.comp q.radius_limit).const_mul 4
      exact (phase_region_at q Γ).mono fun p hp => mul_pos (by norm_num) hp.1
    have ht : Tendsto (fun p => 1 / Γ.radial (4 * p.1)) q.phase (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hs.comp hr)
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [phase_region_at q Γ] with p hp
    rw [Real.norm_eq_abs, mass, shortAt, sum_window, Ring.Zone.sum]
    refine Ring.abs_avg_le_of_forall fun i hi => ?_
    have hx := hp.2 i hi
    have hb := Ring.shell_radius_at (Γ := Γ) Pole.tip_norm hp.1 hx
    have hpos := zone_pos_at hp.1 hx
    rw [mul_one]
    change |(Γ.kernel 0 (point p.2.2 i))⁻¹| ≤ _
    rw [abs_of_pos (inv_pos.mpr hpos), ← one_div]
    exact one_div_le_one_div_of_le (Γ.positive (mul_pos (by norm_num) hp.1))
      (hd (by linarith only [hp.1,hb.1]) (by linarith only [hp.1,hb.2]))
  near := by
    intro ε hε
    filter_upwards [phase_region_at q Γ,
      (q.radial_zero.comp q.radius_limit).eventually_lt_const (half_pos hε)] with p hp hr i hi
    have hs : p.1 < ε / 2 := hr
    exact (zone_norm_at hp.1 (hp.2 i (window_mem hi))).2.trans (by linarith only [hs,hε])

private theorem mix_of_short (Γ : Gauge)
    (h : Thin q.main q.phase Prod.snd (fun p => shortAt Γ p.1 p.2)) :
    Thin q.main q.spread Prod.snd (fun p => mixAt Γ p.1 p.2) where
  stage := q.spread_snd
  pos := by
    filter_upwards [q.spread_all (P := fun r a => 0 ≤ shortAt Γ r a) h.pos] with p hp
    exact smul_nonneg (by positivity) (Finset.sum_nonneg hp)
  small := by
    refine (q.mean_limit (F := fun r a => mass (shortAt Γ r a)) h.small).congr fun p => ?_
    exact (sum_mix_at Γ p.1 p.2 (fun _ => 1)).symm
  near := by
    intro ε hε
    have hs := q.spread_all (P := fun r a =>
      ∀ i ∈ (shortAt Γ r a).support, ‖point a.2 i‖ ≤ ε) (h.near ε hε)
    filter_upwards [hs] with p hp i hi
    obtain ⟨r,hr,hi⟩ := mix_mem_at hi
    exact hp r hr i hi

theorem short_thin_at (h : Ring.Control ν z Γ) :
    Thin q.main q.phase Prod.snd (fun p => shortAt Γ p.1 p.2) :=
  thin_of_radial q Γ (fun hr hrt => h.decrease hr hrt) h.singular

theorem mix_thin_at (h : Ring.Control ν z Γ) :
    Thin q.main q.spread Prod.snd (fun p => mixAt Γ p.1 p.2) :=
  mix_of_short q Γ (short_thin_at q h)

theorem short_thin (h : 1/2 < Δ) (hu : Δ ≤ 3/4) :
    Thin q.main q.phase Prod.snd (fun p => short Δ p.1 p.2) := by
  have _ := hu
  have hd : 0 < Δ := by linarith only [h]
  refine thin_of_radial q (homogeneous Δ) (fun hr hrt => factor_antitone hd hr hrt) ?_
  exact tendsto_rpow_neg_nhdsGT_zero (by linarith only [hd] : -2 * Δ < 0)

theorem mix_thin (h : 1/2 < Δ) (hu : Δ ≤ 3/4) :
    Thin q.main q.spread Prod.snd (fun p => mix Δ p.1 p.2) :=
  mix_of_short q (homogeneous Δ) (short_thin q h hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
