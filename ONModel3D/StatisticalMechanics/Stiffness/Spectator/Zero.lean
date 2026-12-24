module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Exchange

/-! The gain of the third colour without a field, in the form used in
uniform-phase-diagram/ordering/stiffness-gap.md, (1). All coordinate planes have the
same curvature, so the share of the third colour multiplies the curvature -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane
open FixedCenter.Large.Response (swapSpin swapSpin_apply mean_swap energy_zero)
open FixedCenter.Large.Cylinder (twisted)
open LayerBridge.Capacity (exchange)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J : E → ℝ} {α : E → ℝ}

/-- Without a field two planes with a common axis have the same curvature. -/
theorem curvature_swap (hab : a ≠ b) (hbc : b ≠ c) (α : E → ℝ) :
    curvature u v J b c (exchange (N := N) u v J) α =
      curvature u v J a b (exchange (N := N) u v J) α := by
  have h1 (s : Spin N) : (swapSpin a c s).val a = s.val c := by
    rw [swapSpin_apply, Equiv.swap_apply_left]
  have h2 (s : Spin N) : (swapSpin a c s).val b = s.val b := by
    rw [swapSpin_apply, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
  have hc (σ : I → Spin N) : cost u v J a b α (fun i => swapSpin a c (σ i)) =
      cost u v J b c α σ := by
    simp only [cost, contact, h1, h2]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hf (σ : I → Spin N) : flow u v J a b α (fun i => swapSpin a c (σ i)) ^ 2 =
      flow u v J b c α σ ^ 2 := by
    rw [← neg_sq (flow u v J b c α σ)]
    refine congrArg (· ^ 2) ?_
    simp only [flow, wedge, h1, h2, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  have e1 := mean_swap (a := a) (c := c) (u := u) (v := v) (J := J) (cost (N := N) u v J a b α)
  have e2 := mean_swap (a := a) (c := c) (u := u) (v := v) (J := J)
    fun σ : I → Spin N => flow u v J a b α σ ^ 2
  simp only [hc] at e1
  simp only [hf] at e2
  rw [curvature, curvature, ← e1, ← e2]

omit [Fintype E] in
theorem spun_zero_field [Fintype E] (α : E → ℝ) :
    spun a b u v J (energy (N := N) a u v J 0 0) α = twisted (N := N) a b u v J α := by
  rw [energy_zero, spun, twisted]
  refine congrArg Complex.re (integral_congr_ae (.of_forall fun σ => ?_))
  simp only [FixedCenter.Large.Cylinder.total_eq, Complex.exp_add, Complex.ofReal_exp]

/-- The gain without a field. -/
theorem spectator_gain_zero (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    {S D : Finset E} {φ : I → ℝ} (h0 : ∀ e, e ∉ S → α e = 0)
    (h1 : ∀ e, |α e| ≤ 1) (hφ : ∀ e, e ∉ D → α e = φ (v e) - φ (u e))
    {K V : ℝ} (hK : 0 ≤ K) (hJK : ∀ e ∈ S, J e ≤ K) (hV : 1 ≤ V) (hS : (S.card : ℝ) ≤ V)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ 2 / 2 * ((1 + rate V) * curvature u v J a b (exchange (N := N) u v J) α) -
      6 * Real.exp (2 * K) * (r ^ 2 * V / (2 + Real.log V) ^ 2) ≤
      Real.log (twisted (N := N) a b u v (doubled D J) (fun e => r * α e) /
        partition (exchange (N := N) u v J)) := by
  classical
  have h := spectator_gain_log (N := N) (u := u) (v := v) (h := 0) hab hac hbc hJ (fun _ => le_rfl)
    h0 h1 hφ hK hJK hV hS hr0 hr1
  rw [spun_zero_field, energy_zero, curvature_swap (a := a) hab hbc] at h
  rwa [one_add_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
