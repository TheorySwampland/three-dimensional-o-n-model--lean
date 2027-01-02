module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Test
import Mathlib.Analysis.Analytic.Uniqueness

/-! A neighborhood estimate gives one uniform test along all stationary unit directions of every analytic lift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter Reference Metric
open scoped Topology

variable {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype κ]
    {h : E → κ → ℝ} {P : E → Prop}

theorem Tests.of_near (ha : AnalyticAt ℝ h 0)
    (hp : ∀ᶠ z in 𝓝 (0:E), h z = 0 → P z) : Tests h P := by
  intro ι hι π hπ hz
  have ht : Tendsto π (𝓝 0) (𝓝 0) := hz ▸ hπ.continuousAt.tendsto
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp
    (hπ.eventually_analyticAt.and (ht.eventually (ha.eventually_analyticAt.and hp)))
  filter_upwards [ball_mem_nhds (0 : ℝ) hr] with t htr v hv hs
  let L := fun s : ℝ => (0 : ι → ℝ) + s • v
  have hd {s : ℝ} (hs : s ∈ ball 0 r) : dist (L s) 0 < r := by
    rw [show L s = 0 + s • v from rfl,dist_eq_norm,add_sub_cancel_left,norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans_lt (by simpa using hs)
  have hb : AnalyticOnNhd ℝ (h ∘ π ∘ L) (ball 0 r) := by
    intro s hs'
    obtain ⟨hπ,hh,_⟩ := hball (hd hs')
    have hl : AnalyticAt ℝ L s := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact (hh.comp hπ).comp hl
  exact (hball (hd htr)).2.2 (hb.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℝ) r).isPreconnected (mem_ball_self hr) hs htr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
end
