module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Finite

/-! For each fixed cover the short-time coefficient leaves a predictable
residue. Letting the cap radius tend to zero cancels the dimension term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular

open MeasureTheory Filter
open Direction (layerMean)
open Cylinder.Frame (normal)
open Shape (widths d)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ μ : ℝ} {R j m : ℕ}

variable {δ : ℝ}

def target (N : ℕ+) (ρ μ δ : ℝ) :=
  bonus N * μ^2 - ((2:ℝ)^(-d N) * (ρ/(2*2*(1-δ^2)))) *
    (((N.val:ℝ)-1)*μ^2/ρ + δ)

theorem target_zero (N : ℕ+) (hρ : 0 < ρ) (μ : ℝ) :
    target N ρ μ 0 = μ^2 * (2:ℝ)^(-d N) := by
  unfold target bonus d
  field_simp
  ring

theorem choose_radius (N : ℕ+) (hρ : 0 < ρ) (hμ : 0 < μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ μ^2*((2:ℝ)^(-d N)-ε) < target N ρ μ δ := by
  have hc : ContinuousAt (target N ρ μ) 0 := by
    unfold target
    fun_prop (disch := norm_num)
  have h₀ : μ^2*((2:ℝ)^(-d N)-ε) < target N ρ μ 0 := by
    rw [target_zero N hρ]
    exact mul_lt_mul_of_pos_left (sub_lt_self _ hε) (sq_pos_of_pos hμ)
  have hs := hc.tendsto.eventually_const_lt h₀
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < 1 ∧
      μ^2*((2:ℝ)^(-d N)-ε) < target N ρ μ δ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds one_pos),
      nhdsWithin_le_nhds hs] with δ hδ hδ' hv
    exact ⟨hδ,hδ',hv⟩
  exact he.exists

theorem trial_limit (hμ : 0 < μ) (h : Input N β ρ μ) (hR : 0 < R)
    (p : Cover N δ) (hδ : δ < 1) :
    Tendsto (fun L => bonus N * (μ^2 - error N L β μ) -
        p.rate L ρ R * (((N.val:ℝ)-1)*μ^2/ρ + δ) - error N L β μ)
      widths (𝓝 (target N ρ μ δ)) := by
  have he := error_limit hμ h
  have hr := p.rate_limit ρ hδ hR
  simpa only [target,sub_zero] using
    ((((he.const_sub (μ^2)).const_mul (bonus N)).sub
      (hr.mul_const (((N.val:ℝ)-1)*μ^2/ρ + δ))).sub he)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end
