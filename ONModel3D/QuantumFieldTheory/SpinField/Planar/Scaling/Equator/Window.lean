module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Read
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! Two quiet integer observations on a sequence of real passages.
The available window grows, while the possible loss on it tends to zero.
Both observations remain deep inside the same trimmed passage. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window

open Filter
open scoped Topology

/-- Uniform convergence to a fixed level over the moving real windows. -/
def Flat (M : ℕ → ℝ → ℝ) (L t : ℕ → ℝ) (q : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ u : ℝ, |u - t k| ≤ L k → |M k u - q| < ε

variable {M : ℕ → ℝ → ℝ} {L e l r t : ℕ → ℝ} {q δ : ℝ}

theorem Flat.comp (h : Flat M L t q) {b : ℕ → ℕ} (hb : Tendsto b atTop atTop) :
    Flat (M ∘ b) (L ∘ b) (t ∘ b) q :=
  fun ε hε => hb.eventually (h ε hε)

/-- Values at any choice of points inside the windows converge to the level. -/
theorem Flat.tendsto (h : Flat M L t q) {u : ℕ → ℝ}
    (hu : ∀ᶠ k in atTop, |u k - t k| ≤ L k) :
    Tendsto (fun k => M k (u k)) atTop (𝓝 q) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h ε hε, hu] with k hk hku
  rw [Real.dist_eq]
  exact hk (u k) hku

theorem Flat.oscillation (h : Flat M L t q) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ u v : ℝ, |u - t k| ≤ L k → |v - t k| ≤ L k →
      |M k u - M k v| < ε := by
  filter_upwards [h (ε / 2) (half_pos hε)] with k hk u v hu hv
  have hv' := hk v hv
  rw [abs_sub_comm] at hv'
  exact (abs_sub_le (M k u) q (M k v)).trans_lt
    ((add_lt_add (hk u hu) hv').trans_eq (add_halves ε))

/-- The same pair of sampled times controls both end depths, their
separation and the two limiting levels. -/
theorem pair (hδ : 0 < δ) (hL : Tendsto L atTop atTop)
    (hsmall : Tendsto (fun k => e k * L k) atTop (𝓝 0))
    (hs : ∀ᶠ k in atTop, Slope (M k) (l k) (r k) (e k))
    (hdrop : ∀ᶠ k in atTop, 0 ≤ l k ∧ l k ≤ r k ∧
      q + 2 * δ ≤ M k (l k) ∧ M k (r k) ≤ q - 2 * δ) :
    ∃ p t : ℕ → ℕ, (∀ᶠ k in atTop, p k < t k) ∧
      Tendsto (fun k => (p k : ℝ) - (l k + 2 * L k)) atTop atTop ∧
      Tendsto (fun k => (r k - 2 * L k) - (t k : ℝ)) atTop atTop ∧
      Tendsto (fun k => (t k : ℝ) - p k) atTop atTop ∧
      Flat M L (fun k => p k) (q + δ) ∧ Flat M L (fun k => t k) (q - δ) := by
  have hzero (c : ℝ) : Tendsto (fun k => c * (e k * L k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsmall.const_mul c
  have hbig := hL.eventually_ge_atTop 1
  have hsel : ∀ᶠ k in atTop, ∃ p t : ℕ, Reading (M k) (l k) (r k) q δ (e k) (L k) p t := by
    filter_upwards [hs, hdrop, hbig, (hzero 6).eventually_lt_const hδ] with k hk hd hl he
    exact hk.read hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 hδ hl he
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsel
  choose! p t hpt using hN
  have hr := eventually_atTop.mpr ⟨N, hpt⟩
  have hgap : Tendsto (fun k => (t k : ℝ) - p k) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hL
    filter_upwards [hr, hbig] with k hk hl
    linarith only [hk.gap, hk.room, hl]
  refine ⟨p, t, ?_, tendsto_atTop_mono' atTop ?_ hL,
    tendsto_atTop_mono' atTop ?_ hL, hgap, ?_, ?_⟩
  · filter_upwards [hgap.eventually_gt_atTop 0] with k hk
    exact Nat.cast_lt.mp (sub_pos.mp hk)
  · filter_upwards [hr, hbig] with k hk hl
    linarith only [hk.left, hk.room, hl]
  · filter_upwards [hr, hbig] with k hk hl
    linarith only [hk.right, hk.room, hl]
  · intro ε hε
    filter_upwards [hr, (hzero 4).eventually_lt_const hε] with k hk he u hu
    exact (hk.upper u hu).trans_lt he
  · intro ε hε
    filter_upwards [hr, (hzero 4).eventually_lt_const hε] with k hk he u hu
    exact (hk.lower u hu).trans_lt he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window
