module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Exchange

/-! A fixed real test of any finite stationary jet is a bounded table. Recover the discounted weighted norm directly from the lifted analytic symbol. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Network Network.Flow
open Letter.Period
open Letter.Period.Magnetic.Germ (sample sample_linear)
open Network.Flow.Joint.Density (read sheet chart scalar Reading)
open scoped Classical Topology

variable {κ P J : Type} [MeasurableSpace P] [CommRing J] [Algebra ℝ J]
    {F G : Frame κ} {o : F.Tables} {d : ℕ}
    (D : Fin d → MvPowerSeries (Fin d) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (z : Fin d → J)
    (t : Grade.Gain F o) (η : Wide) {x : (Fin d → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ x 0) (hb : x 0 = F.slice t.sheet η.width)
    (hr : G.ratio.val = F.ratio.val) (hc : t.a*F.cost ≤ G.cost)

set_option maxHeartbeats 1400000

open Joint.Density (sample_form sheet_analytic sheet_base)
variable {V : F.Quantity o P} {n : P → ℕ}

theorem bounded (E : F.Quantity o P)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o η.width)
    (μ : Module.Dual ℝ (Separated.Quotient D M)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |μ (read o η x D M E p)| ≤ C * E.weight.level η p := by
  have ha := E.analytic.comp_of_eq (sheet_analytic o η hx) (sheet_base o η h₀)
  obtain ⟨y,hy⟩ := sample_linear D M ha μ
  refine ⟨‖y‖,norm_nonneg _,fun p => ?_⟩
  have hp : 0 < E.weight.level η p := mul_pos (E.weight.pos p) (Real.exp_pos _)
  have hh : μ (read o η x D M E p) = E.weight.level η p * y (η,p) := by
    rw [sample_form o η D M hx h₀ E p]
    simp only [mul_comm _ (E.weight.level η p)]
    exact hy (E.weight.level η p • Table.eval (η,p))
  rw [hh,abs_mul,abs_of_pos hp,mul_comm]
  have hv := Table.norm_eval_le y (η,p)
  rw [Real.norm_eq_abs] at hv
  exact mul_le_mul_of_nonneg_right hv hp.le

include hx hb

theorem lifted (h : t.Lift V n) (μ : Module.Dual ℝ (Separated.Quotient D M)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, t.a^(n p) * |μ (read o η (t.down ∘ x) D M V p)| ≤
      C * V.weight.level η p := by
  obtain ⟨E,he,hs⟩ := h
  obtain ⟨C,hC,hv⟩ := bounded D M η E hx hb μ
  have hx' := (t.down.analyticAt _).comp hx
  have h₀ : (t.down ∘ x) 0 = F.slice o η.width := by
    rw [Function.comp_apply,hb,t.down_slice]
  refine ⟨C,hC,fun p => ?_⟩
  have H := hv p
  have heq : scalar t.sheet η x E p =
      fun y => t.a^(n p) * scalar o η (t.down ∘ x) V p y := by
    funext y
    have hz : Joint.Density.chart t.sheet η x y = Grade.boost t.a (Joint.Density.chart o η (t.down ∘ x) y) := by
      rw [Joint.Density.chart,Joint.Density.chart,Joint.Density.sheet,Joint.Density.sheet,Function.comp_apply,← t.down_put,
        Grade.value_discount,t.recover]
    rw [scalar,scalar,hz,hs _ _ (Set.mem_univ _)]
  rw [he,Joint.Density.read,heq,Grade.Gain.sample_scalar D M _
    (Joint.Density.analytic o η hx' h₀ V p),map_smul,smul_eq_mul,abs_mul,
    abs_of_pos (pow_pos (one_pos.trans_le t.one) _)] at H
  exact H

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
