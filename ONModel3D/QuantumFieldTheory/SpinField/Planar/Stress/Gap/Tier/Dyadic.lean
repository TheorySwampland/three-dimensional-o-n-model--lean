module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Hankel

/-! # Reflection inequalities with one height tending to zero -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace Chart

variable {a : Space} {q r : ℝ} {g : Space → ℝ} (c : Chart a)

theorem probe_cont_at (h : Growth q g) (hr : 0 < r) {s : ℝ} (hs : 0 < s) :
    ContinuousAt (fun t => probe r (c.row g t)) s := by
  obtain ⟨C,_,hb⟩ := c.row_bound h (half_pos hs)
  have hs' : ∀ᶠ t in 𝓝 s, s/2 ≤ |t| :=
    (lt_mem_nhds (half_lt_self hs)).mono fun t ht => le_trans ht.le (le_abs_self t)
  refine tendsto_integral_filter_of_dominated_convergence (fun z => heat r z * C) ?_ ?_
    ((heat_integrable (by decide : 0 < 2) hr).mul_const C) ?_
  · filter_upwards [eventually_ne_nhds hs.ne'] with t ht
    exact (c.row_integrable h hr ht).aestronglyMeasurable
  · filter_upwards [hs'] with t ht
    exact .of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heat_pos _ _)]
      exact mul_le_mul_of_nonneg_left (hb t ht _) (heat_pos _ _).le
  · refine .of_forall fun z => tendsto_const_nhds.mul ?_
    have hp : Continuous (fun t => c.pt t z) :=
      c.cont.comp (continuous_id.prodMk continuous_const)
    exact (h.cont _ (c.ne hs.ne' z)).tendsto.comp (hp.tendsto _)

theorem probe_doubling (h : Slice q a g) (hr : 0 < r) (hq : q < 1)
    (t : ℝ) (ht : 0 < t) :
    2 * probe r (c.row g t) ≤ probe r (c.row g 0) + probe r (c.row g (2*t)) := by
  let P (u : ℝ) := probe r (c.row g u)
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₀ : Tendsto (fun u => P (u+u)) (𝓝[>] 0) (𝓝 (P 0)) :=
    (c.cont_zero h.toGrowth hr hq).tendsto.comp (by simpa using hu.add hu)
  have h₁ : Tendsto (fun u => P (u+t)) (𝓝[>] 0) (𝓝 (P t)) :=
    (c.probe_cont_at h.toGrowth hr ht).tendsto.comp (by simpa using hu.add_const t)
  apply le_of_tendsto_of_tendsto (h₁.const_mul 2) (h₀.add_const (P (2*t)))
  filter_upwards [self_mem_nhdsWithin] with u hp
  have hp' := c.pair_nonneg h hr hp ht (-1)
  change 2 * P (u+t) ≤ P (u+u) + P (2*t)
  rw [two_mul t]
  unfold P
  linarith

theorem probe_bound (h : Growth q g) (hr : 0 < r) :
    ∃ B : ℝ, ∀ t : ℝ, 1 ≤ t → probe r (c.row g t) ≤ B := by
  obtain ⟨C,_,hb⟩ := c.row_bound h one_pos
  refine ⟨∫ z : Plane, heat r z * C, fun t ht =>
    integral_mono (c.row_integrable h hr (one_pos.trans_le ht).ne')
      ((heat_integrable (by decide : 0 < 2) hr).mul_const C) ?_⟩
  intro z
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (hb t (ht.trans (le_abs_self t)) z)) (heat_pos _ _).le

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
