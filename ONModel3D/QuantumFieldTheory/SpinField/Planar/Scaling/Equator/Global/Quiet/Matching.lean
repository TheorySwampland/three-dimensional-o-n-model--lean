module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Centre
import Mathlib.Tactic.Linarith

/-! Two orders of truncation for integer tube readings. The shortened
middle is estimated at a fixed angular cut. The end estimates need
only a separate constant for each fixed integer mesh. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set
open scoped Topology

/-- Both entries contain the same pole. The total includes all circles
and the second entry uses the truncated central pressure. -/
structure Comparison (A : ℕ → ℕ → ℝ) (P : ℝ → ℕ → ℝ) : Prop where
  order : ∀ i, Antitone (fun j => A j i)
  middle : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ ε > 0, ∃ j, ∀ᶠ i in atTop,
    A j i ≤ P a i + ε
  tips : ∀ j, ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop,
    P a i ≤ A j i + C * a

/-- The central pressure recovers the same sequence at all sufficiently
small fixed cuts. The recovered sequence need not be bounded in advance. -/
def Aligned (P : ℝ → ℕ → ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop, |P a i - v i| < ε

variable {A : ℕ → ℕ → ℝ} {P : ℝ → ℕ → ℝ} {v L : ℕ → ℝ} {q : ℝ}

namespace Comparison

theorem close (h : Comparison A P) (hp : Aligned P v) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ i in atTop, |A j i - v i| < ε := by
  obtain ⟨a, ha, hcut⟩ := (h.middle.and (hp _ (half_pos hε))).exists
  obtain ⟨j, hj⟩ := ha _ (half_pos hε)
  filter_upwards [eventually_ge_atTop j] with k hk
  obtain ⟨C, hC⟩ := h.tips k
  have hzero : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hv := hzero.const_mul C
  rw [mul_zero] at hv
  obtain ⟨b, hb, hb', hbC⟩ :=
    (hC.and ((hp _ (half_pos hε)).and (hv.eventually_lt_const (half_pos hε)))).exists
  filter_upwards [hj, hcut, hb, hb'] with i hi ha' hi' h'
  refine abs_lt.mpr ⟨?_, ?_⟩
  · change C * b < ε / 2 at hbC
    linarith only [hi', (abs_lt.mp h').1, hbC]
  · have hm : A k i ≤ A j i := h.order i hk
    linarith only [hi, hm, (abs_lt.mp ha').2]

theorem calibrate (h : Comparison A P) (hp : Aligned P v)
    (hl : ∀ᶠ j in atTop, Tendsto (A j) atTop (𝓝 (L j)))
    (hv : Tendsto v atTop (𝓝 q)) : Tendsto L atTop (𝓝 q) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / 3 := by linarith only [hε]
  filter_upwards [hl, h.close hp _ hδ] with j hj hc
  obtain ⟨i, hi, hv', hj'⟩ := (hc.and ((Metric.tendsto_nhds.mp hv _ hδ).and
    (Metric.tendsto_nhds.mp hj _ hδ))).exists
  rw [Real.dist_eq] at hv' hj' ⊢
  rw [abs_sub_comm] at hj'
  have ha := (abs_sub_le (L j) (A j i) q).trans
    (add_le_add le_rfl (abs_sub_le (A j i) (v i) q))
  linarith only [ha, hi, hv', hj']

/-- One fixed table controls both indices of the sequence. Hence the
same number is obtained by taking either order of approximation. -/
theorem common (h : Comparison A P) (hp : Aligned P v)
    (hl : ∀ᶠ j in atTop, Tendsto (A j) atTop (𝓝 (L j))) :
    ∃ q : ℝ, Tendsto v atTop (𝓝 q) ∧ Tendsto L atTop (𝓝 q) := by
  have hc : CauchySeq v := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have hδ : 0 < ε / 4 := by linarith only [hε]
    obtain ⟨j, hj, ha⟩ := (hl.and (h.close hp _ hδ)).exists
    have hnear : ∀ᶠ i in atTop, dist (v i) (L j) < ε / 2 := by
      filter_upwards [ha, Metric.tendsto_nhds.mp hj _ hδ] with i hi hlim
      rw [Real.dist_eq] at hlim ⊢
      rw [abs_sub_comm] at hi
      exact (abs_sub_le _ (A j i) _).trans_lt (by linarith only [hi, hlim])
    obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
    refine ⟨N, fun a ha b hb => (dist_triangle _ (L j) _).trans_lt ?_⟩
    rw [dist_comm (L j)]
    exact (add_lt_add (hN _ ha) (hN _ hb)).trans_eq (add_halves ε)
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨q, hq, h.calibrate hp hl hq⟩

end Comparison

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
