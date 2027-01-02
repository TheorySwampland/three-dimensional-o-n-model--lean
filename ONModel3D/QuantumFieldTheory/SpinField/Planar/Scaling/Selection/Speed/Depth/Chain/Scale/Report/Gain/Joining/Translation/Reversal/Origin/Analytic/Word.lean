module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate.Word
import Mathlib.Tactic.Ring

/-! Uniform normalized coefficients of the physical word along the curve, with the gain on every mark. -/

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

include hx hb hd hγ h₀ hr hc

theorem ray_word :
    ∃ C ≥ (1:ℝ), ∀ u (w : Flow.Family) (i : ℕ),
      Transfer.amount t.a w * |Arc.coeff 0 (fun z => R₀ u z w) i| ≤
        C^(1+i) * load G.ratio.val G.cost η.val w := by
  obtain ⟨C,hC,h⟩ := ray_lifted t η hx hb hd hγ h₀ (t.read id measurable_id)
  refine ⟨C,hC,fun u w i => ?_⟩
  let b := |Arc.coeff 0 (fun z => R₀ u z w) i|
  have h₁ : t.a^Grade.total w * b ≤ C^(1+i) * F.diagram.level η w := h u w i
  let q := Real.exp (η.val * expense F.ratio.val w.2)
  have h₂ : F.diagram.level η w = F.diagram.amp w * q := rfl
  have h₃ : load G.ratio.val G.cost η.val w = G.diagram.amp w * q := by
    change _ = _ * Real.exp (η.val * expense F.ratio.val w.2)
    rw [← hr]
    rfl
  have ht : 0 < Transfer.amount t.a w := pow_pos (one_pos.trans_le t.one) _
  have hq : 0 < q := Real.exp_pos _
  rw [h₂] at h₁
  rw [h₃]
  apply le_of_mul_le_mul_left _ (pow_pos (one_pos.trans_le t.one) (Grade.total w))
  calc
    _ = Transfer.amount t.a w * (t.a^Grade.total w * b) := mul_left_comm _ _ _
    _ ≤ Transfer.amount t.a w * (C^(1+i) * (F.diagram.amp w * q)) :=
      mul_le_mul_of_nonneg_left h₁ ht.le
    _ = C^(1+i) * q * (Transfer.amount t.a w * F.diagram.amp w) := by ring
    _ ≤ C^(1+i) * q * (t.a^Grade.total w * G.diagram.amp w) :=
      mul_le_mul_of_nonneg_left (amplitude t hr hc w)
        (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) hq.le)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
