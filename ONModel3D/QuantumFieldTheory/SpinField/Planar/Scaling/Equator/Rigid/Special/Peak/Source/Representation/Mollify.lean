module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Weight
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A fixed sequence of smooth probability densities recovers any integrable density almost everywhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

open Motion
open Diagonal (price)
open Equator.Quiet.Sphere (chord)
open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos

open Equator.Quiet.Sphere (smooth_radius)
open QFTInfra.Foundation (radius)
open ContinuousLinearMap
open scoped Convolution

def bump (n : ℕ) : ContDiffBump (0 : Point 2) :=
  ⟨(1 / (n+1)) / 2, 1 / (n+1), by positivity, half_lt_self (by positivity)⟩

def sample (n : ℕ) (q x : Point 2) := (bump n).normed volume (q-x)

theorem sample_nonneg (n : ℕ) (q x : Point 2) : 0 ≤ sample n q x :=
  (bump n).nonneg_normed (μ := volume) _

theorem sample_smooth (n : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (sample n)) :=
  ((bump n).contDiff_normed (μ := volume)).comp (contDiff_fst.sub contDiff_snd)

theorem sample_bound (n : ℕ) : ∃ B : ℝ, ∀ q x, |sample n q x| ≤ B := by
  obtain ⟨B,hB⟩ := ((bump n).continuous_normed (μ := volume)).bounded_above_of_compact_support
    ((bump n).hasCompactSupport_normed (μ := volume))
  exact ⟨B,fun q x => by rw [← Real.norm_eq_abs]; exact hB (q-x)⟩

theorem sample_test (n : ℕ) (q : Point 2) : SmoothTest (sample n q) := by
  obtain ⟨B,hB⟩ := sample_bound n
  exact ⟨(sample_smooth n).comp (contDiff_const.prodMk contDiff_id),B,hB q⟩

theorem damp_joint : ContDiff ℝ ∞ (Function.uncurry damp) := by
  have hq : ContDiff ℝ ∞ (fun x : Point 2 => 1 + radius x ^ 2 / 4) :=
    contDiff_const.add (smooth_radius.div_const 4)
  have hc : ContDiff ℝ ∞ (Function.uncurry chord) :=
    (smooth_radius.comp (contDiff_fst.sub contDiff_snd)).div
      ((hq.comp contDiff_fst).mul (hq.comp contDiff_snd)) (fun _ => by positivity)
  exact (((Cap.smooth_chord 0).comp contDiff_snd).pow 2).mul (hc.pow 2)

theorem sample_limit {k : Point 2 → ℝ} (hi : Integrable k) :
    ∀ᵐ q ∂volume, Tendsto (fun n => ∫ x, sample n q x * k x) atTop (𝓝 (k q)) := by
  have ht : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hr : ∀ᶠ n in atTop, (bump n).rOut ≤ 2*(bump n).rIn :=
    .of_forall fun n => by simp [bump]; linarith
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    ht hr hi.locallyIntegrable] with q hq
  simpa only [convolution_eq_swap,lsmul_apply,smul_eq_mul,sample] using hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation
end
