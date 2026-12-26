module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone

/-! Averaging over a second probe site preserves the uniform row
estimate. Its singular part has exponent 3 − 2Δ, which is positive,
so the cutoff can be fixed before taking the mesh limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Filter NonGaussian
open Harmonic.Spatial (point)
open Collision.Ring (avg link factor)
open Collision.Projection (probeSites)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem link_nonneg (h : Regular ν z Δ) (n : ℕ) (i j : Site) : 0 ≤ link ν z n i j :=
  mul_nonneg (sq_nonneg _) (Threshold.twoPoint_nonneg h.free _)

theorem near_mono (W : Peak.Windows) (n : ℕ) {δ η : ℝ} (hle : δ ≤ η) :
    near W n δ ⊆ near W n η := by
  intro ij hij
  obtain ⟨hi,hj⟩ := Finset.mem_filter.mp hij
  exact Finset.mem_filter.mpr ⟨hi,hj.trans hle⟩

theorem far_card_le (W : Peak.Windows) (n : ℕ) (η : ℝ) :
    (far W n η).card ≤ (probeSites W n).card ^ 3 := by
  classical
  unfold far
  refine (Finset.card_filter_le _ _).trans_eq ?_
  rw [Finset.card_product, Finset.card_product]
  ring

private theorem row_zero (h : Regular ν z Δ) (C r : ℝ) :
    Tendsto (fun δ : ℝ => C * (δ ^ 3 / r ^ 3) * (factor Δ δ + 1)) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < ((3 : ℕ) : ℝ) + -2 * Δ := by
    norm_num
    linarith only [h.upper]
  have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := (((ht.rpow_const (.inr hp.le)).add (ht.pow 3)).div_const (r^3)).const_mul C
  rw [Real.zero_rpow hp.ne', zero_pow (by decide : 3 ≠ 0), add_zero, zero_div, mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [Real.rpow_add (show 0 < δ from hδ), Real.rpow_natCast, factor]
  ring

theorem near_small (h : Regular ν z Δ) (W : Peak.Windows) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      (∑ ij ∈ near W n δ, (link ν z n ij.1 ij.2 + 1)) / (probeSites W n).card ^ 2 ≤ ε := by
  obtain ⟨C,_,hc⟩ := Ring.near_row_bound h
  filter_upwards [self_mem_nhdsWithin, (row_zero h C W.r).eventually_le_const hε] with δ hδ he
  filter_upwards [hc W.r W.pos δ hδ] with n hn
  rw [near, Finset.sum_filter, Finset.sum_product, sq, div_mul_eq_div_div, Finset.sum_div]
  change avg n W.g W.r (fun i => avg n W.g W.r fun j =>
    if dist (point n i) (point n j) ≤ δ then link ν z n i j + 1 else 0) ≤ ε
  exact Ring.avg_le_of_forall fun i _ => (hn W.g i).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
