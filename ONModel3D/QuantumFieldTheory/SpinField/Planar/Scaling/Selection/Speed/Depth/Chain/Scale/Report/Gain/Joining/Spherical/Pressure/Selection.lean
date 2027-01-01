module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target
import Mathlib.Tactic.Linarith

/-! Pick the integer block scale first, then the working radius,
coefficient bounds, cutoff and common source amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure


open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

structure Selected (b d σ r L C N D K M : ℝ) (a : Schedule) (P : Prefix a) : Prop where
  scale : a.b = b
  degree : a.d₀ = d
  rate : a.σ = σ
  radius : a.r = r
  slope : a.L = L
  cost : P.C = C
  count : a.N = N
  coefficient : a.D = D
  source : M ≤ P.M
  error : P.C*K^2 + M ≤ a.H
  tangent : K ≤ P.A
  small : ∀ d' ≥ d, ∀ m, K * size a.ε (a.u d') m 0 ≤ a.r

theorem select {A d σ : ℝ} (ha : 0 ≤ A) (hσ : 0 < σ) (hd : σ < 2*d - 3) :
    ∀ᶠ n : ℕ in atTop, 1 < n ∧
      ∀ r C N D K M eps : ℝ, 0 < r → 0 ≤ C → 0 ≤ N → 0 ≤ K → 0 ≤ M → 0 < eps →
        ∃ (a : Schedule) (P : Prefix a), a.ε ≤ eps ∧
          Selected n d σ r (A*(n:ℝ)^3 + 1) C N D K M a P := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Tuning.scale ha hσ hd)] with n hn
  obtain ⟨hb,h⟩ := hn
  have hρ := rpow_lt_one_of_one_lt_of_neg hb (neg_neg_of_pos hσ)
  have hρ' := rpow_pos_of_pos (zero_lt_one.trans hb) (-σ)
  refine ⟨by exact_mod_cast hb,?_⟩
  intro r C N D K M eps hr hc hN hk hm heps
  obtain ⟨T,ht,k,hk₀,ht₁,hL,hC,hk₁,M',hm',C',hc',hmC,htC,F,hF,hε⟩ :=
    Target.schedule hc hρ' hρ (fun x z hx hz => h r x z hr hx hz)
      K hm (add_nonneg (mul_nonneg hc (sq_nonneg K)) hm)
  obtain ⟨ε,⟨h₁,h₂⟩,h₃,h₄⟩ := (hε.and ((show ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z from self_mem_nhdsWithin).and
    ((eventually_le_nhds heps).filter_mono nhdsWithin_le_nhds))).exists
  let a : Schedule := ⟨n,σ,d,r,C',A*(n:ℝ)^3+1,F,ε,N,D,hb,hσ,hd,hN,h₂⟩
  let P : Prefix a := ⟨k,C,M',T,hk₀,hr,h₃,ht₁,hL,hC,hk₁,hc',hmC,htC,h₁⟩
  refine ⟨a,P,h₄,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hm',hF,ht,?_⟩
  intro d' hd' m
  have hu := a.estimates (d := d') hd'
  have hv : K ≤ 2*a.C+1 := by
    change K ≤ 2*C'+1
    linarith
  exact (mul_le_mul_of_nonneg_right hv (mul_nonneg hu.amplitude (pow_nonneg hu.source _))).trans
    (hu.small_at m 0).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
