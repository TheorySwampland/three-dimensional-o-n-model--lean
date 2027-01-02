module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Act
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Series

/-! Compare both the original and the padded diagram prices after the gain. Keeping the gap exponent explicit permits an independent large-distance estimate. -/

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

include hr hc

theorem amplitude (w : Flow.Family) :
    Transfer.amount t.a w * F.diagram.amp w ≤ t.a^Grade.total w * G.diagram.amp w := by
  have hp := one_pos.trans_le t.one
  have hm := pow_pos (markPrice_pos F.ratio.property) (count w.2)
  have hw := pow_le_pow_right₀ t.one (Grade.count_le w)
  change t.a^count w.2 * (F.cost^w.1 * markPrice F.ratio.val^count w.2) ≤
    t.a^Grade.total w * (G.cost^w.1 * markPrice G.ratio.val^count w.2)
  rw [hr]
  refine (mul_le_mul_of_nonneg_right hw (mul_nonneg (pow_nonneg F.cost_pos.le _) hm.le)).trans ?_
  rw [pow_add,mul_assoc,← mul_assoc (t.a^w.1),← mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_pos hp F.cost_pos).le hc _) hm.le) (pow_nonneg hp.le _)

theorem extended (w : Flow.Family) (q : Flow.Sphere) :
    Transfer.amount t.a w * F.diagram.amp (pad w q) ≤
      t.a^Grade.total w * F.cost * G.diagram.amp w := by
  have he := Origin.padded hr hc ⟨0,le_rfl,zero_le_one⟩ w q
  rw [Slot.price,show Wide.val ⟨0,le_rfl,zero_le_one⟩ = 0 from rfl,zero_mul,Real.exp_zero,mul_one] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
