module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Estimate
import Mathlib.Tactic

/-! Uniform convergence of the mean-square errors in the discrete
forward/backward integration-by-parts formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open Mesh MeasureTheory Filter
open scoped Topology

theorem choose_tolerance (ι : Type) [Fintype ι] (b C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℝ, ∀ᶠ n in atTop, bound ι b C K δ (size b n) < ε := by
  have hc : Continuous (fun δ => bound ι b C 0 δ 0) := by
    unfold bound leading
    fun_prop
  have h₀ : bound ι b C 0 0 0 < ε := by simpa [bound, leading] using hε
  have hu : ∀ᶠ δ : ℝ in 𝓝[>] 0, bound ι b C 0 δ 0 < ε :=
    (hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds).eventually_lt_const h₀
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,he⟩ := (hp.and hu).exists
  refine ⟨δ,hδ,fun K => ?_⟩
  have ht : Continuous (bound ι b C K δ) := by unfold bound; fun_prop
  exact ((ht.tendsto 0).comp (size_tendsto b)).eventually_lt_const (by
    simpa only [bound, mul_zero] using he)

variable {ι Θ : Type} [Fintype ι] [DecidableEq ι]
    {b : ℝ} {a : Θ → Scalar ι} {Z : Θ → Vector ι}

theorem eventually_error (hb : 0 < b) (h : Regular b a Z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : Θ,
      Integrable (fun W => (error (a θ) (Z θ) b n W) ^ 2) (law (2*n) ι (size b n)) ∧
      (∫ W, (error (a θ) (Z θ) b n W) ^ 2 ∂law (2*n) ι (size b n)) ≤ ε := by
  obtain ⟨C,_,hc⟩ := h.controls
  obtain ⟨δ,hδ,hu⟩ := choose_tolerance ι b C hε
  obtain ⟨K,_,hk⟩ := h.moduli hδ
  filter_upwards [eventually_gt_atTop 0, (size_tendsto b).eventually_lt_const one_pos,
    hu K] with n hn h1 hu' θ
  have he := (hc θ).estimate hb hn h1.le (hk θ)
  exact ⟨he.mem.integrable_sq,he.le.trans hu'.le⟩

theorem uniform_error (hb : 0 < b) (h : Regular b a Z) :
    TendstoUniformly (fun n θ =>
      ∫ W, (error (a θ) (Z θ) b n W) ^ 2 ∂law (2*n) ι (size b n)) (fun _ => 0) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_error hb h (half_pos hε)] with n he θ
  rw [dist_zero_left, Real.norm_of_nonneg (integral_nonneg fun W => sq_nonneg _)]
  exact (he θ).2.trans_lt (half_lt_self hε)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end
