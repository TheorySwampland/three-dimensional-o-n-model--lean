module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate.Symbol
import Mathlib.Tactic.Ring

/-! Every stationary word test, including the empty family, has its full marked weight at the chosen width. -/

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

include hx hb hr hc

theorem word_bound (μ : Module.Dual ℝ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Flow.Family,
      Transfer.amount t.a w * |μ (Joint.Density.word D M π o η (t.down ∘ x) w)| ≤
        C * load G.ratio.val G.cost η.val w := by
  obtain ⟨C,hC,h⟩ := lifted D M t η hx hb (t.read id measurable_id)
    (μ.comp π.toLinearMap)
  refine ⟨C,hC,fun w => ?_⟩
  let b := |μ (Joint.Density.word D M π o η (t.down ∘ x) w)|
  have h₁ : t.a^Grade.total w * b ≤ C * F.diagram.level η w := h w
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
    _ ≤ Transfer.amount t.a w * (C * (F.diagram.amp w * q)) :=
      mul_le_mul_of_nonneg_left h₁ ht.le
    _ = C * q * (Transfer.amount t.a w * F.diagram.amp w) := by ring
    _ ≤ C * q * (t.a^Grade.total w * G.diagram.amp w) :=
      mul_le_mul_of_nonneg_left (amplitude t hr hc w) (mul_nonneg hC hq.le)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
