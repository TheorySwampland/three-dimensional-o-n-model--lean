module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Facet

/-! Choose the graph loss first. The uniform price then holds on an
entire right neighborhood, so finitely many other tests can share the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Network Network.Flow
open Letter.Period.Magnetic.Placement (loss)
open Registration
open Filter
open scoped Topology Classical

variable {κ : Type} {F G : Frame κ} {K ε σ : ℝ}

structure Margin (F G : Frame κ) (K σ ε : ℝ) : Prop where
  positive : 0 < ε
  arms : ε * Arm.width F (K/4) ≤ 1
  area : 32^3*ε ≤ 1
  analytic : loss G (32^3*ε) ≤ σ

open Network.Volume (unitVolume)

theorem margins (F G : Frame κ) (K : ℝ) (hσ : 0 < σ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Margin F G K σ ε := by
  let l := 𝓝[>] (0:ℝ)
  have ht : Tendsto id l (𝓝 (0:ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ := ht.mul_const (Arm.width F (K/4))
  have h₂ := ht.const_mul (32^3 : ℝ)
  have h₃ := h₂.mul_const (gapRate G.ratio.val * (8*unitVolume))
  rw [zero_mul] at h₁
  rw [mul_zero] at h₂
  rw [mul_zero,zero_mul] at h₃
  have he : ∀ᶠ e in l, 0 < e := self_mem_nhdsWithin
  filter_upwards [he,h₁.eventually_le_const zero_lt_one,h₂.eventually_le_const zero_lt_one,
    h₃.eventually_le_const hσ] with e h h₁ h₂ h₃
  exact ⟨h,h₁,h₂,h₃⟩

theorem margin (F G : Frame κ) (K : ℝ) (hσ : 0 < σ) :
    ∃ ε : ℝ, Margin F G K σ ε :=
  (margins F G K hσ).exists

theorem narrow (h : Margin F G K σ ε) (book : Mark.Book κ)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∃ μ : Wide, μ.val = x ∧ 0 < μ.val ∧ μ.val < r ∧
      μ.val * Mixed.Pocket.surface (Mixed.Magnetic.width F book) ≤ ε := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hb := ht.mul_const (Mixed.Pocket.surface (Mixed.Magnetic.width F book))
  rw [zero_mul] at hb
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  filter_upwards [hp,ht.eventually_le_const zero_lt_one,ht.eventually (gt_mem_nhds hr),
    hb.eventually_le_const h.positive] with x hx h₁ h₂ h₃
  exact ⟨⟨x,hx.le,h₁⟩,rfl,hx,h₂,h₃⟩

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
