module

public import UniqueCFT.Conformal.Domain.Triple
public import Mathlib.Analysis.InnerProductSpace.Basic
import UniqueCFT.Analysis.Normal.Limit
import UniqueCFT.Conformal.Modular.Inclusion.AxisUnique
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Contractive continuations of heated matrix elements extend to zero heat depth. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null

open Filter Set
open UniqueCFT.Diamond.Domain (UpperBound)
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem heated_dist (V P : ℝ → H →L[ℂ] H)
    (hadd : ∀ r > 0, ∀ s > 0, P (r + s) = P r * P s)
    (x : H) (F : H → ℝ → ℂ → ℂ)
    (hF : ∀ y d, UpperBound (F y d) (‖x‖ * ‖y‖))
    (hreal : ∀ y d, 0 < d → ∀ t : ℝ, F y d t = ⟪x, V t (P d y)⟫_ℂ)
    (y : H) {r s : ℝ} (hr : 0 < r) (hrs : r < s) {z : ℂ} (hz : 0 ≤ z.im) :
    dist (F y s z) (F y r z) ≤ ‖x‖ * ‖P (s - r) y - y‖ := by
  let w := P (s - r) y - y
  have hsplit : P s = P r * P (s - r) := by
    rw [← hadd r hr (s - r) (sub_pos.mpr hrs), add_sub_cancel]
  have he (t : ℝ) : F y s t - F y r t = F w r t := by
    rw [hreal y s (hr.trans hrs), hreal y r hr, hreal w r hr, hsplit, mul_apply_eq_comp]
    simp only [w, map_sub, inner_sub_right]
  have hez : F y s z - F y r z = F w r z := by
    rcases eq_or_lt_of_le hz with hzero | hpos
    · rw [← show (z.re : ℂ) = z from Complex.ext rfl hzero, he]
    · exact UniqueCFT.Modular.Inclusion.unique_on_ray (b := 0)
        ((hF y s).hol.sub (hF y r).hol) (hF w r).hol
        (fun t _ => ((hF y s).cont.sub (hF y r).cont) t (by simp))
        (fun t _ => (hF w r).cont t (by simp)) (fun t _ => he t) hpos
  rw [dist_eq_norm, hez]
  exact (hF w r).bound z hz

/-- Removing the positive heat depth preserves the same closed half-plane bound. -/
theorem scalar_boundary [CompleteSpace H] (V P : ℝ → H →L[ℂ] H)
    (hadd : ∀ r > 0, ∀ s > 0, P (r + s) = P r * P s)
    (h0 : ∀ y, Tendsto (fun s => P s y) (𝓝[>] (0 : ℝ)) (𝓝 y))
    (h : ∀ x y, ∀ d > 0, ∃ f : ℂ → ℂ, UpperBound f (‖x‖ * ‖y‖) ∧
      ∀ t : ℝ, f t = ⟪x, V t (P d y)⟫_ℂ)
    (x y : H) :
    ∃ f : ℂ → ℂ, UpperBound f (‖x‖ * ‖y‖) ∧ ∀ t : ℝ, f t = ⟪x, V t y⟫_ℂ := by
  have hex (u : H) (d : ℝ) : ∃ F : ℂ → ℂ, UpperBound F (‖x‖ * ‖u‖) ∧
      (0 < d → ∀ t : ℝ, F t = ⟪x, V t (P d u)⟫_ℂ) := by
    by_cases hd : 0 < d
    · obtain ⟨F,hF,he⟩ := h x u d hd
      exact ⟨F,hF,fun _ => he⟩
    · exact ⟨fun _ => 0, ⟨differentiableOn_const 0, continuousOn_const, fun _ _ => by simp [mul_nonneg]⟩,
        fun hd' => (hd hd').elim⟩
  choose F hF hreal using hex
  let d (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have hpos (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hd : Tendsto d atTop (𝓝[>] (0 : ℝ)) := tendsto_inv_atTop_nhdsGT_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let C : Set ℂ := {z | 0 ≤ z.im}
  have hc : UniformCauchySeqOn (fun n => F y (d n)) atTop C := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    have hh : Tendsto (fun s => ‖x‖ * ‖P s y - y‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [sub_self, norm_zero, mul_zero] using ((h0 y).sub_const y).norm.const_mul ‖x‖
    obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hh (gt_mem_nhds hε))
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hd (Ioo_mem_nhdsGT hδ))
    have hlt {m n : ℕ} (hm : m ≥ N) (hl : d n < d m) (z : ℂ) (hz : z ∈ C) :
        dist (F y (d m) z) (F y (d n) z) < ε := by
      have hi : d m - d n ∈ Ioo (0 : ℝ) δ :=
        ⟨sub_pos.mpr hl, (sub_lt_self _ (hpos n)).trans (hN m hm).2⟩
      exact (heated_dist V P hadd x F hF hreal y (hpos n) hl hz).trans_lt (hδ' hi)
    refine ⟨N, fun m hm n hn z hz => ?_⟩
    rcases lt_trichotomy (d n) (d m) with hl | he | hl
    · exact hlt hm hl z hz
    · simpa only [he, dist_self] using hε
    · rw [dist_comm]
      exact hlt hn hl z hz
  let f (z : ℂ) := limUnder atTop (fun n => F y (d n) z)
  have hf (z : ℂ) (hz : z ∈ C) : Tendsto (fun n => F y (d n) z) atTop (𝓝 (f z)) :=
    tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp (hc.cauchy_map hz))
  have hu := hc.tendstoUniformlyOn_of_tendsto hf
  refine ⟨f, ⟨?_, hu.continuousOn (Eventually.of_forall fun n => (hF y (d n)).cont).frequently, ?_⟩, ?_⟩
  · exact (UniqueCFT.NormalFamily.limit_open (isOpen_lt continuous_const Complex.continuous_im)
      (fun n => (hF y (d n)).hol) (fun n z hz => (hF y (d n)).bound z (show 0 < z.im from hz).le)
      (fun z hz => hf z (show 0 < z.im from hz).le)).1
  · intro z hz
    exact le_of_tendsto (hf z hz).norm (.of_forall fun n => (hF y (d n)).bound z hz)
  · intro t
    refine tendsto_nhds_unique (hf t (by simp [C])) ?_
    simp only [hreal y _ (hpos _)]
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).inner
      ((V t).continuous.tendsto y |>.comp ((h0 y).comp hd))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null
end
