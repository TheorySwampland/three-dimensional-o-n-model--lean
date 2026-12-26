module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Box
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone

/-! Averaging over a second probe site preserves the uniform row
estimate. Each quartering costs at most a factor of sixteen, so
the volume of a shrinking cube absorbs the singularity uniformly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Filter NonGaussian
open Harmonic.Spatial (point)
open Collision.Ring (avg link)
open Collision.Projection (probeSites)
open scoped Topology

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Δ : ℝ}

theorem link_nonneg_at (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ) (i j : Site) :
    0 ≤ link ν z n i j :=
  mul_nonneg (sq_nonneg _) (Threshold.twoPoint_nonneg hν _)

theorem link_nonneg (h : Regular ν z Δ) (n : ℕ) (i j : Site) : 0 ≤ link ν z n i j :=
  link_nonneg_at h.free z n i j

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

section

variable (ha : ∀ {r t : ℝ}, 0 < r → r ≤ t → Γ.rate t ≤ Γ.rate r)
    (hq : ∀ {r : ℝ}, 0 < r → Γ.rate (r/4) ≤ 16 * Γ.rate r)

include ha hq

private theorem rate_square {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) :
    δ^2 * Γ.rate δ ≤ 16 * Γ.rate 1 := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1/4 : ℝ) < 1)
  induction n generalizing δ with
  | zero => exact (hd.not_gt (by simpa only [pow_zero] using hn)).elim
  | succ n ih =>
    by_cases he : 1/4 ≤ δ
    · exact (mul_le_of_le_one_left (Γ.pos hδ).le (pow_le_one₀ hδ.le hd)).trans
        ((ha (by norm_num) he).trans (hq zero_lt_one))
    have hp : 0 < 4*δ := by positivity
    have hs := hq hp
    rw [show 4*δ / 4 = δ by ring] at hs
    rw [pow_succ] at hn
    calc
      _ ≤ δ^2 * (16 * Γ.rate (4*δ)) := mul_le_mul_of_nonneg_left hs (sq_nonneg δ)
      _ = (4*δ)^2 * Γ.rate (4*δ) := by ring
      _ ≤ _ := ih hp (by linarith only [he]) (by linarith only [hn])

private theorem row_zero (C r : ℝ) :
    Tendsto (fun δ : ℝ => C * (δ ^ 3 / r ^ 3) * (Γ.rate δ + 1)) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu := ht.mul_const (16 * Γ.rate 1)
  rw [zero_mul] at hu
  have hs : Tendsto (fun δ : ℝ => δ^3 * Γ.rate δ) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hu
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_nonneg (pow_nonneg (show 0 < δ from hδ).le _) (Γ.pos hδ).le
    filter_upwards [self_mem_nhdsWithin, ht.eventually_le_const zero_lt_one] with δ hδ hd
    rw [show δ^3 = δ * δ^2 by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left (rate_square ha hq hδ hd) (show 0 < δ from hδ).le
  have hl := (((hs.add (ht.pow 3)).div_const (r^3)).const_mul C)
  rw [zero_pow (by decide : 3 ≠ 0), add_zero, zero_div, mul_zero] at hl
  exact hl.congr fun δ => by ring

private theorem near_small_of (hν : IsFreeBoundaryState betaChi ν) (hb : Ring.BoxBound ν z Γ)
    (W : Peak.Windows) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in Γ.net,
      (∑ ij ∈ near W n δ, (link ν z n ij.1 ij.2 + 1)) / (probeSites W n).card ^ 2 ≤ ε := by
  obtain ⟨C,_,hc⟩ := Ring.near_row_bound_at hν hb
  filter_upwards [self_mem_nhdsWithin, (row_zero ha hq C W.r).eventually_le_const hε] with δ hδ he
  filter_upwards [hc W.r W.pos δ hδ] with n hn
  rw [near, Finset.sum_filter, Finset.sum_product, sq, div_mul_eq_div_div, Finset.sum_div]
  change avg n W.g W.r (fun i => avg n W.g W.r fun j =>
    if dist (point n i) (point n j) ≤ δ then link ν z n i j + 1 else 0) ≤ ε
  exact Ring.avg_le_of_forall fun i _ => (hn W.g i).trans he

end

theorem near_small_at (h : Ring.Control ν z Γ) (hb : Ring.BoxBound ν z Γ)
    (W : Peak.Windows) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in Γ.net,
      (∑ ij ∈ near W n δ, (link ν z n ij.1 ij.2 + 1)) / (probeSites W n).card ^ 2 ≤ ε :=
  near_small_of h.anti h.quarter h.free hb W hε

theorem near_small (h : Regular ν z Δ) (W : Peak.Windows) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      (∑ ij ∈ near W n δ, (link ν z n ij.1 ij.2 + 1)) / (probeSites W n).card ^ 2 ≤ ε :=
  near_small_of (Γ := Ring.homogeneous Δ)
    (fun {_ _} => Ring.factor_antitone (by linarith only [h.lower]))
    (fun {_} => Ring.factor_quarter h) h.free (Ring.box_bound h) W hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
