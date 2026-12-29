module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Arc.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Arc.Pass
import Mathlib.Tactic.Ring

/-! # Passage through zero real time

The first mode shows that the two orders have the same boundary
value. The constant mode then identifies the limit of the original
unsmoothed matrix elements at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc

open Filter MeasureTheory Set Complex
open scoped Real Topology

variable {ι : Type*} {l : Filter ι} [l.NeBot]
    {f g : ι → ℂ → ℂ} {F G : ℂ → ℂ} {r d : ℝ}

omit [l.NeBot] in
private theorem edge_limit (hf : Interior l f F) (hr : 0 < r) :
    Tendsto (fun i => edge (f i) r) l (𝓝 (edge F r)) := by
  obtain ⟨_,hc,hb⟩ := hf.bound
  simp only [edge_eq_weight]
  exact (pass_weight hc hr hf.entire hf.continuous hb hf.limit).const_mul _

theorem Interior.equal (hf : Interior l f F) (hg : Interior l g G)
    (hd : 0 < d) (h : Defect l f g d) : F 0 = G 0 := by
  have he : weight F =ᶠ[𝓝[>] (0:ℝ)] weight G := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)]
      with r hr hrd
    have ht := tendsto_nhds_unique ((edge_limit hf hr).sub (edge_limit hg hr))
      (h.edge hf.entire hg.entire hr (show r < d from hrd).le)
    rw [sub_eq_zero,edge_eq_weight,edge_eq_weight] at ht
    exact mul_left_cancel₀ (ofReal_ne_zero.mpr (ne_of_gt hr)) ht
  exact mul_left_cancel₀ (by norm_num : (-2:ℂ) ≠ 0)
    (tendsto_nhds_unique ((weight_limit hf.continuous).congr' he) (weight_limit hg.continuous))

omit [l.NeBot] in
private theorem fixed (hf : Interior l f F) (hg : Interior l g G)
    (hr : 0 < r) (hrd : r ≤ d) (h : Defect l f g d) :
    Tendsto (fun i => (2*π:ℂ)*f i 0) l (𝓝 (mass F r + mass G r)) := by
  obtain ⟨_,hc,hb⟩ := hf.bound
  obtain ⟨_,hc',hb'⟩ := hg.bound
  have h₁ := pass_mass hc hr hf.entire hf.continuous hb hf.limit
  have h₂ := pass_mass hc' hr hg.entire hg.continuous hb' hg.limit
  have h₃ := h.mass hf.entire hg.entire hr hrd
  simpa only [sub_sub_cancel,sub_zero] using (h₁.add h₂).sub h₃

theorem Interior.zero (hf : Interior l f F) (hg : Interior l g G)
    (hd : 0 < d) (h : Defect l f g d) : Tendsto (fun i => f i 0) l (𝓝 (F 0)) := by
  have hfg := hf.equal hg hd h
  have ht := fixed hf hg hd le_rfl h
  have he : Tendsto (fun r => mass F r + mass G r) (𝓝[>] (0:ℝ))
      (𝓝 (mass F d + mass G d)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)]
      with r hr hrd
    exact tendsto_nhds_unique ht (fixed hf hg hr (show r < d from hrd).le h)
  have hv := tendsto_nhds_unique he
    ((mass_limit hf.continuous).add (mass_limit hg.continuous))
  rw [← hfg,show (π:ℂ)*F 0 + π*F 0 = (2*π:ℂ)*F 0 by ring] at hv
  rw [hv] at ht
  have hπ : (2*π:ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')
  simpa only [mul_div_cancel_left₀ _ hπ] using ht.div_const (2*π:ℂ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc
end
