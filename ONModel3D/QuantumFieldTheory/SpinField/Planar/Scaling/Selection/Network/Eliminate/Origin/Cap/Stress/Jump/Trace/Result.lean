module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Jump.Trace.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Jump.Trace.Side

/-! Each one-sided plane trace converges uniformly on a compact family
of separated configurations. The marks off the plane may vary in time,
and the limiting trace depends continuously on the configuration. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Set Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress.WardFlux Stress.WardFlux.Single
open scoped Topology ContDiff

theorem plane_traces {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ}
    (hg : Fields G) (l : Fin n → Fin 2) {Y : Set (Config 2 n)}
    (hY : IsCompact Y) (hy : ∀ y ∈ Y, Function.Injective y)
    {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (he : ∀ i, (∀ y ∈ Y, y i 0 = 0 ∧ f =ᶠ[𝓝 ⟨y i 1,y i 2⟩] fun _ => 1) ∨
      (∀ y ∈ Y, y i 0 ≠ 0)) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ F, ContinuousOn F Y ∧ TendstoUniformlyOn
      (fun s y => ∫ z : ℂ, f z * entry G l y 0 0 ![σ*s,z.re,z.im]) F (𝓝[>] 0) Y := by
  obtain ⟨c,g,hs,hb,heq,ho,ht⟩ := Jump.moving_cutoff hY hf hc he
  obtain ⟨R,hR,hsmall⟩ := Jump.cylinder_radius hb
  let H (y : Config 2 n) (x : Point 2) := -σ * (Jump.side σ).indicator (Jump.density G l g y) x
  have hi (y) (h : y ∈ Y) : Integrable (H y) :=
    ((Jump.weight_integrable hg l (hy y h) hs hb (heq y h)).indicator
      (Jump.measurable_side σ)).const_mul _
  have hle (y) (_ : y ∈ Y) (x) : |H y x| ≤ |Jump.density G l g y x| := by
    have h : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    unfold H
    rw [abs_mul,abs_neg,h,one_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
    exact norm_indicator_le_norm_self _ _
  refine ⟨fun y => ∫ x, H y x,?_,?_⟩
  · unfold H
    simp_rw [integral_const_mul,integral_indicator (Jump.measurable_side σ)]
    refine continuousOn_const.mul (continuousOn_integral_of_compact_support
      (f := Jump.density G l g) hb.isCompact ?_ (fun y x _ h => Jump.density_zero G l y h))
    exact fun v hv => (Jump.density_continuous hg l (hy _ hv.1) hs (heq _ hv.1) v.2).continuousWithinAt
  · refine (Jump.uniform_exhaust_of_le hg l hY hy hs hb heq hsmall hi hle).congr ?_
    have hk : Tendsto (fun s : ℝ => σ*s) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [mul_zero] using hid.const_mul σ
    filter_upwards [Ioo_mem_nhdsGT hR,hk.eventually ht] with s hs' ht'
    intro y h
    exact Jump.face_trace hg l (hy y h) hs hb (heq y h) (ho y h) hR hsmall hs'.1 hs'.2 hσ ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
