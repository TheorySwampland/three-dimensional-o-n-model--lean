module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate.Place
import Mathlib.Tactic.Ring

/-! The actual density at a prescribed insertion site is controlled at all orders. Its budget depends on the padded diagram but has a common convergence radius. -/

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

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {T : Tuning κ} {W : Flow.Family → ℝ}
    (hf : Fit F) (S : F.Solvable ι T d o W)

local notation "P₀" => (fun u (w : Flow.Family) (q : Flow.Sphere) (i : Fin d) (z : ℝ) =>
  S.density.form (R₀ u z) (w,q,i))

def weightAt (G : Frame κ) (η : Wide) (w : Flow.Family) (q : Flow.Sphere) :=
  G.diagram.amp w * Real.exp (η.val * expense G.ratio.val (pad w q).2)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem weightAt_pos (G : Frame κ) (η : Wide) (w : Flow.Family) (q : Flow.Sphere) :
    0 < weightAt G η w q :=
  mul_pos (G.diagram.pos _) (Real.exp_pos _)

include hx hb hd hγ h₀ hr hc hf

theorem ray_density :
    ∃ C ≥ (1:ℝ), ∀ u (w : Flow.Family) (q : Flow.Sphere),
      Legal F.protect F.ratio.val w.2 → ∀ i, Budget (P₀ u w q i) C
        (C * F.cost * weightAt G η w q / Transfer.amount t.a w) := by
  obtain ⟨C,hC,h⟩ := ray_lifted t η hx hb hd hγ h₀ (t.density S)
  refine ⟨C,hC,fun u w q hw i => ?_⟩
  have ha := (t.down.analyticAt _).comp hx
  have hx₀ : (t.down ∘ x) 0 = F.slice o η.width := by
    rw [Function.comp_apply,hb,t.down_slice]
  have ht : 0 < Transfer.amount t.a w := pow_pos (one_pos.trans_le t.one) _
  have h₀' := zero_le_one.trans hC
  refine ⟨(Joint.Density.analytic o η ha hx₀ S.density (w,q,i)).comp_of_eq (along_analytic hγ (δ u)) (along_zero h₀ (δ u)),h₀',
    div_nonneg (mul_nonneg (mul_nonneg h₀' F.cost_pos.le) (weightAt_pos ..).le) ht.le,fun j => ?_⟩
  let b := Real.exp (η.val * expense F.ratio.val (pad w q).2)
  have hb' : 0 < b := Real.exp_pos _
  have h₁ : t.a^Grade.total w * |Arc.coeff 0 (P₀ u w q i) j| ≤
      C^(1+j) * (F.diagram.amp (pad w q) * b) := by
    have he := h u (w,q,i) j
    simp only [Grade.Gain.atPlace,Grade.amount_eq hf.one (Grade.Gain.large F) hw] at he
    exact he
  rw [← mul_div_assoc,le_div_iff₀ ht,weightAt,hr,mul_comm _ (Transfer.amount t.a w)]
  apply le_of_mul_le_mul_left _ (pow_pos (one_pos.trans_le t.one) (Grade.total w))
  calc
    _ = Transfer.amount t.a w * (t.a^Grade.total w * |Arc.coeff 0 (P₀ u w q i) j|) :=
      mul_left_comm _ _ _
    _ ≤ Transfer.amount t.a w * (C^(1+j) * (F.diagram.amp (pad w q) * b)) :=
      mul_le_mul_of_nonneg_left h₁ ht.le
    _ = C^(1+j) * b * (Transfer.amount t.a w * F.diagram.amp (pad w q)) := by ring
    _ ≤ C^(1+j) * b * (t.a^Grade.total w * F.cost * G.diagram.amp w) :=
      mul_le_mul_of_nonneg_left (extended t hr hc w q)
        (mul_nonneg (pow_nonneg h₀' _) hb'.le)
    _ = _ := by unfold b; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
