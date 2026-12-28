module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Survive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin.Result

/-! Long-interval retention on the original periodic graph.
A prepared family determines the clock law. The comparison and
survival constants are chosen before the wave parameters. For each
sufficiently large length the estimate is uniform in the entire
schedule, all terminal charts, and all exterior radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain

open Filter MeasureTheory NonGaussian Budget StatisticalMechanics.PhaseDiagram
open Long.Stage (guards eventually_short envelope_pos factor_pos)
open Long.Cone.Close (potential_bound)
open NonGaussian.Threshold (free_at_chi boxSum_pos boxSum_scale)
open Critical (slidingConstant slidingConstant_pos)

local notation "ν" => XY.freeState betaChi

variable {α τ : ℝ} {W : ℕ → Prop}

theorem Record.Prepared.estimate_of_limit (h : Record.Prepared ν α W)
    (hα : 0 < α) (hα' : α < 1/8) (hτ : 0 < τ) (hτ' : τ < 1)
    (hclock : ∀ M : ℕ, 16 ≤ M → ∃ (ρ : ℝ) (r : Arrival.Demand), 0 ≤ ρ ∧ ρ < 3 ∧
      Supplied r ∧ (∀ v S, Arrival.Wide S r v → S.Bounds ν v) ∧
      Arrival.LimitOn ν α M ρ r W) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ k₀ : ℕ in atTop, ∃ (δ : ℝ) (J : ℕ),
      0 < δ ∧ δ + 1/(k₀:ℝ)^2 ≤ 1/1000000 ∧
        ∀ᶠ k : ℕ in atTop, Estimate W α τ K δ k₀ k J := by
  let ξ := τ/16
  let ε := ξ^2/4
  have hξ : 0 < ξ := by unfold ξ; positivity
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨σ,U,hσ,hσ',hU,hfast⟩ := h.fast free_at_chi hα hα' he
  have hp : 0 ≤ σ := by linarith only [hα',hσ]
  obtain ⟨B,hB⟩ := Displace.collar
  obtain ⟨M,R,hM,hR,haccess⟩ := available hp hσ' hB
  obtain ⟨ρ,r,hρ,hρ',hr,hb,ht⟩ := hclock M hM
  have hl : Arrival.LowerOn M r W := Arrival.lower_on free_at_chi hM
    (.of_forall fun v hv => (h.selected v hv).weak hα.le)
    (.of_forall fun v _ S _ hS => hb v S hS)
  obtain ⟨V,c,A,hV,hc,hc',hA,hs⟩ :=
    Arrival.survival_on free_at_chi (h.scope free_at_chi hα hα') hα hα' hξ hM hl ht potential_bound
  let γ := 1-τ/4
  have hγ : 1-τ/2 < γ := by unfold γ; linarith only [hτ]
  have hprice := Margin.price_after_on free_at_chi h.quiet hρ hρ'
    (show γ < 1 by unfold γ; linarith only [hτ])
  obtain ⟨d,hd,hm⟩ := mean free_at_chi
  have hg := growth_dyadicLog (boxSum_pos free_at_chi) slidingConstant_pos
    (fun _ _ => boxSum_scale free_at_chi)
  filter_upwards [eventually_ge_atTop 8,eventually_ge_atTop ((↑(B*16:ℕ):ℝ)+1),
    eventually_ge_atTop ((M:ℝ)+2)] with K hK hB' hM'
  filter_upwards [eventually_short,eventually_gt_atTop 0] with k₀ hn hn'
  obtain ⟨δ,J,u,hδ,hsm,hguard⟩ := guards hK hB' hn' hn hc hc' hξ
  have hf := Long.Stage.factor_pos ((by norm_num : (0:ℝ) ≤ 8).trans hK) hδ hR hV hU σ u
  have hclose := Long.recurrence_close (boxSum_pos free_at_chi) hg
    (envelope_pos (2*A/d) (Real.logb 2 slidingConstant) hd).le hf.le hξ
    (show 4*ξ ≤ τ by unfold ξ; linarith only [hτ])
    (show ε < ξ^2 by unfold ε; linarith only [sq_pos_of_pos hξ]) 4
  refine ⟨δ,J,hδ,hsm,?_⟩
  filter_upwards [hguard,hclose] with k hk hck
  exact estimate_on h hα.le hτ' hγ hprice hV.le hA hξ.le
    ((by decide : 1 ≤ 12).trans hB.1) hM hM' hg hd hm hp hU.le hR hs
    (haccess r hr) hk hck (hfast k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
end
