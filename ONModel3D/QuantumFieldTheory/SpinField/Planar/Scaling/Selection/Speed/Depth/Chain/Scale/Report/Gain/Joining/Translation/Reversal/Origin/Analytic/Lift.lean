module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate.Symbol
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Exterior

/-! Along a single observed arc the weighted norm bound comes from a single analytic symbol. The gain is retained at every order and every position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Finset Filter Network Network.Flow
open Shield.Frontier.Letter.Activation.Record
open Joint.Density (sheet scalar sheet_analytic sheet_base)
open Shield.Spectator.Family (Across along_analytic along_zero)
open scoped Classical Topology

variable {κ P : Type} [MeasurableSpace P]
    {F G : Frame κ} {o : F.Tables} {d : ℕ}
    (t : Grade.Gain F o) (η : Wide) {x : (Fin d → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ x 0) (hb : x 0 = F.slice t.sheet η.width)
    {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {δ : V → X} (hd : ∀ i, ‖δ i‖ ≤ 1)
    {γ : X → Fin d → ℝ} (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0)
    {v : V → ℝ → Fin d → ℝ} (hv : Across δ v)
    (hr : G.ratio.val = F.ratio.val) (hc : t.a*F.cost ≤ G.cost)

set_option maxHeartbeats 1500000

local notation "R₀" => (fun u => Start.Contact.raw F o η ((t.down ∘ x) ∘ along γ δ u))

include hd hγ h₀

theorem ray_symbol (E : F.Quantity o P)
    (hx : AnalyticAt ℝ x 0) (hb : x 0 = F.slice o η.width) :
    ∃ C ≥ (1:ℝ), ∀ u p i, |Arc.coeff 0 (scalar o η x E p ∘ along γ δ u) i| ≤
      C^(1+i) * E.weight.level η p := by
  let f := E.map ∘ sheet o η x
  have ha : AnalyticAt ℝ f 0 :=
    E.analytic.comp_of_eq (sheet_analytic o η hx) (sheet_base o η hb)
  obtain ⟨C,hC,hb'⟩ := along_bound hd hγ h₀ ha
  refine ⟨C,hC,fun u p i => ?_⟩
  have hp : 0 < E.weight.level η p := mul_pos (E.weight.pos p) (Real.exp_pos _)
  let L := E.weight.level η p • Table.eval (η,p)
  have h₁ := along_analytic hγ (δ u)
  have h₂ := along_zero h₀ (δ u)
  have he : scalar o η x E p ∘ along γ δ u =ᶠ[𝓝 0] L ∘ (f ∘ along γ δ u) := by
    have ht := h₁.continuousAt.tendsto
    rw [zero_smul,h₀] at ht
    filter_upwards [ht.eventually (Joint.Density.formula o η hx hb E p)] with y hy
    change scalar o η x E p (γ (y • δ u)) = L (f (γ (y • δ u)))
    rw [← hy]
    exact mul_comm _ _
  rw [ray_eval (ha.comp_of_eq h₁ h₂) L he]
  unfold L
  rw [_root_.smul_apply,smul_eq_mul,Table.eval_apply,
    abs_mul,abs_of_pos hp,mul_comm]
  exact mul_le_mul_of_nonneg_right ((Table.norm_eval_le _ _).trans (hb' u i)) hp.le

include hx hb in
theorem ray_lifted {V₀ : F.Quantity o P} {n : P → ℕ} (h : t.Lift V₀ n) :
    ∃ C ≥ (1:ℝ), ∀ u p i,
      t.a^(n p) * |Arc.coeff 0 (fun y => V₀.form (R₀ u y) p) i| ≤
        C^(1+i) * V₀.weight.level η p := by
  obtain ⟨E,he,hs⟩ := h
  obtain ⟨C,hC,hv⟩ := ray_symbol η hd hγ h₀ E hx hb
  have hx' := (t.down.analyticAt _).comp hx
  have hx₀ : (t.down ∘ x) 0 = F.slice o η.width := by
    rw [Function.comp_apply,hb,t.down_slice]
  refine ⟨C,hC,fun u p i => ?_⟩
  have ha : AnalyticAt ℝ (fun y => V₀.form (R₀ u y) p) 0 :=
    (Joint.Density.analytic o η hx' hx₀ V₀ p).comp_of_eq (along_analytic hγ (δ u)) (along_zero h₀ (δ u))
  have heq : scalar t.sheet η x E p ∘ along γ δ u =ᶠ[𝓝 0] fun y => t.a^(n p) * V₀.form (R₀ u y) p := by
    refine .of_forall fun y => ?_
    have hz : Joint.Density.chart t.sheet η x (along γ δ u y) =
        Grade.boost t.a (Joint.Density.chart o η (t.down ∘ x) (along γ δ u y)) := by
      rw [Joint.Density.chart,Joint.Density.chart,sheet,sheet,Function.comp_apply,← t.down_put,
        Grade.value_discount,t.recover]
    rw [Function.comp_apply,scalar,hz,hs _ _ (Set.mem_univ _)]
    rfl
  have H := hv u p i
  rw [he,ray_mul ha heq,abs_mul,abs_of_pos (pow_pos (one_pos.trans_le t.one) _)] at H
  exact H

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
