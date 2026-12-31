module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Specialize
import Mathlib.Tactic.NormNum

/-! The scalar stationary reading of the analytic column is the sum
of the individual marked levels with their inverse period powers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Letter.Period Letter.Period.Magnetic.Germ
open Chart (analytic_comp)
open Slot (Room Mass)
open Module Filter
open scoped Topology

variable {ι G κ : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {F : Frame κ} {q γ : ℝ} {u : Wide} (h : Room F q u γ)
    (D : ι → MvPowerSeries ι ℝ) (M : ℕ)
    {c : (ι → ℝ) → Column G (Mass F q)} {L : (ι → ℝ) → G →L[ℝ] G}
    {T : (ι → ℝ) → Mass F q →L[ℝ] ℝ}

local notation "W" => Mass F q

private theorem arm_power (c : Column G W) {A : G →L[ℝ] G}
    (hA : |(1/2:ℝ)| * ‖A‖ < 1) (n : ℕ) :
    armOp h G n (Flow.spread c (powers (1/2) A)) =
      (h.advance n).comp (c.comp (A^(n+1))) := by
  change (h.armTerm n 1).comp (Flow.spread c (powers (1/2) A) n) = _
  have he : h.armTerm n 1 = (2:ℝ)^n • h.advance n := one_smul ℝ _
  rw [he,Flow.spread_apply,powers_apply hA,ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,smul_smul,← mul_pow]
  norm_num

set_option maxHeartbeats 600000 in
theorem sample_arms (hc : AnalyticAt ℝ c 0) (hL : AnalyticAt ℝ L 0)
    (hL₀ : |(1/2:ℝ)| * ‖L 0‖ < 1) (hT : AnalyticAt ℝ T 0)
    (v : G) (μ : Dual ℝ (Separated.Quotient D M)) :
    HasSum (fun n : ℕ => μ (sample D M (fun z =>
      T z (h.advance n (c z ((L z ^ (n+1)) v))))))
      (μ (sample D M (fun z =>
        T z (h.armSum (Flow.spread (c z) (powers (1/2) (L z))) v)))) := by
  have hs := (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Column G W)
    (F := Seq (G →L[ℝ] G) →L[ℝ] Seq (Column G W)) Flow.spread _).comp hc
  have hp := (powers_analytic hL₀).comp hL
  have ht := analytic_comp hT (analyticAt_const (v := ContinuousLinearMap.apply ℝ W v))
  have hnear : ∀ᶠ z in 𝓝 0, |(1/2:ℝ)| * ‖L z‖ < 1 :=
    (continuousAt_const.mul hL.continuousAt.norm).eventually (gt_mem_nhds hL₀)
  refine (sample_operator D M (arm_hasSum h G) (analytic_apply hs hp) ht μ).congr_fun fun n => ?_
  apply congrArg μ
  apply Slot.Grid.congr
  filter_upwards [hnear] with z hz
  simp only [Function.comp_apply]
  rw [arm_power h _ hz]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
