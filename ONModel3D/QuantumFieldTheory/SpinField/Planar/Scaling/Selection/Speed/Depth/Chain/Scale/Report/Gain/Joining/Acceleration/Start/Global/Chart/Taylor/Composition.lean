module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scale.Composition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Coefficient
import Mathlib.Tactic.Positivity

/-! One geometric coefficient bound suffices for every priced real curve through the same analytic base state. This keeps the later directional radius independent of the direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Taylor

open Shield.Frontier.Letter.Activation.Record.Arc (coeff expands)
open Residue (Expands coeffApply)
open Filter Finset
open scoped Classical Topology

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x : ℝ → E} {y : ℝ → F} {z : E} {C D : ℝ}
set_option maxHeartbeats 900000

def Priced (C : ℝ) (x : ℝ → E) := ∀ j, ‖coeff 0 x j‖ ≤ C^(j+1)

theorem norm_series (p : FormalMultilinearSeries ℝ ℝ E) (j : ℕ) : ‖p j‖ = ‖p.coeff j‖ := by
  unfold FormalMultilinearSeries.coeff
  exact (congrArg norm (ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (p j))).symm.trans
    (ContinuousMultilinearMap.norm_mkPiRing ..)

theorem price_series (hx : AnalyticAt ℝ x 0) (h : Priced C x) (j : ℕ) :
    ‖hx.choose j‖ ≤ C*C^j := by
  have he := h j
  rw [coeff,dite_eq_left hx,pow_succ'] at he
  exact (norm_series hx.choose j).trans_le he

theorem composition [CompleteSpace F] {f : E → F}
    (hf : AnalyticAt ℝ f z) (hC : 1 ≤ C) :
    ∃ B ≥ (1:ℝ), ∀ x : ℝ → E, AnalyticAt ℝ x 0 → x 0 = z → Priced C x →
      Priced B (f ∘ x) := by
  obtain ⟨q,L,A,hL,hA,hq,ht⟩ := Selection.Letter.Strip.series hf
  let K := 2*(L*C*C)
  have hc := zero_lt_one.trans_le hC
  have hl := zero_lt_one.trans_le hL
  have hk : 0 < K := by unfold K; positivity
  let B := max 1 (max A K)
  have ha : A ≤ B := (le_max_left ..).trans (le_max_right ..)
  have hb : K ≤ B := (le_max_right ..).trans (le_max_right ..)
  refine ⟨B,le_max_left ..,?_⟩
  intro x hx h₀ hp j
  have hq' : HasFPowerSeriesAt f q (x 0) := by rw [h₀]; exact hq
  have h₁ := hq'.comp hx.choose_spec
  have h₂ := (expands (hf.comp_of_eq hx h₀)).unique (hasFPowerSeriesAt_iff.mp h₁) .rfl
  rw [h₂,← norm_series,pow_succ']
  refine (Selection.Letter.Strip.composed hc.le hC hL hA.le
    (fun k _ => price_series hx hp k) ht j).trans ?_
  exact mul_le_mul ha (pow_le_pow_left₀ hk.le hb _) (pow_nonneg hk.le _) (hA.le.trans ha)

theorem Priced.mono (h : Priced C x) (hC : 0 ≤ C) (hD : C ≤ D) :
    Priced D x := fun j => (h j).trans (pow_le_pow_left₀ hC hD _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Taylor
end
