module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Plan.Cost
import Mathlib.Tactic.Linarith

/-! Choose one stride satisfying both exponential column bounds and
the common projection budget. The physical path can be chosen later. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Filter Tower
open scoped Topology

variable {k γ d θ D δ R p σ μ ρ τ : ℝ} {N b : ℕ} {r : Cost k}

structure Stride (r : Cost k) (b : ℕ) (R p D δ μ σ γ : ℝ) : Prop where
  large : 1 < b
  price : R+γ ≤ p
  tail : (b:ℝ)^(R+γ)*Real.exp (-(1/8*(b:ℝ))) ≤ 1
  column : 2*D*Real.exp δ ≤ r.D
  room : 4*r.C ≤ r.K
  unit : 0 ≤ k
  scale : 24 ≤ μ
  positive : 0 < σ
  gap : 6*σ ≤ γ-3
  good : r.Good b σ

theorem Stride.budget (h : Stride r b R p D δ μ σ γ)
    (hr : 0 < ρ) (ht : τ ∈ Set.Icc (0:ℝ) (Real.log 2)) :
    Budget b γ r.c r.κ r.C k r.K μ r.D σ τ ρ :=
  r.good_budget h.good h.unit h.scale hr ht h.positive h.gap

theorem stride (hN : 1 < N) (hp : R+γ ≤ p) (hD : 2*D*Real.exp δ ≤ r.D)
    (hK : 4*r.C ≤ r.K) (hk : 0 ≤ k) (hμ : 24 ≤ μ) (hσ : 0 < σ)
    (hγ : 6*σ ≤ γ-3) :
    ∀ᶠ n : ℕ in atTop, r.Good (N^(n+1)) σ →
      Stride r (N^(n+1)) R p D δ μ σ γ := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hN).comp (tendsto_add_atTop_nat 1)
  have h₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (R+γ) (1/8) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop.comp ht)
  filter_upwards [h₁.eventually_le_const zero_lt_one] with n hn hg
  refine ⟨one_lt_pow₀ hN (Nat.succ_ne_zero n),hp,?_,hD,hK,hk,hμ,hσ,hγ,hg⟩
  simpa only [Function.comp_apply,neg_mul] using hn

theorem tolerance (hd : 3 < d) (hθ : 0 < θ) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), 0 < σ ∧ 6*σ ≤ d-3 ∧ 6*σ ≤ (3+4*θ)-3 := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hm := ht.const_mul 6
  rw [mul_zero] at hm
  exact Filter.Eventually.and self_mem_nhdsWithin
    ((hm.eventually_le_const (sub_pos.mpr hd)).and (hm.eventually_le_const (by linarith)))

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
