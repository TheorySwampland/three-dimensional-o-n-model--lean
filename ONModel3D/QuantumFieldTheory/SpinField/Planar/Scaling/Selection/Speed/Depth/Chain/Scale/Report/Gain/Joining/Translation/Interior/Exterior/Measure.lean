module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate.Place
import Mathlib.Tactic.Ring

/-! Read the scaled source from the actual high table. The estimate is valid at every requested finite order and for every linear observation of that jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Network Network.Flow
open Network.Flow.Room (Proper Avoids Enclosure around_power)
open Network.Flow.Mark (Book)
open Network.Flow.Joint.Density (Actual Reading atPlace lifted)
open QFTInfra.Foundation (Point radius)
open Letter.Period
open Acceleration.Start
open Acceleration.Start.Transfer (amount)
open Acceleration.Start.Realization
open scoped Classical

variable {κ τ J : Type} [CommRing J] [Algebra ℝ J]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F G : Frame κ} {T : Tuning κ} {o : F.Tables} {W : Flow.Family → ℝ} {d : ℕ}
    {η : Wide} {D : Fin d → MvPowerSeries (Fin d) ℝ} {M : ℕ}
    {π : Reading (Separated.Quotient D M) J} {z : Fin d → J}
    {S : F.Solvable τ T d o W} {b : Book κ}
    {L : Mark.Space J →ₗ[J] J} {P : Module.End J (κ → J)}
    {χ : ℝ → J} {I : Flow.Family → Point 2 → J}

variable (t : Grade.Gain F o) {x : (Fin d → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ x 0) (hb : x 0 = F.slice t.sheet η.width)
    (hr : G.ratio.val = F.ratio.val) (hc : t.a*F.cost ≤ G.cost)

set_option maxHeartbeats 1500000

variable (A : Actual S η (t.down ∘ x) D M π z b L P χ I)

include A

theorem silent (w : Flow.Family) (hw : Proper F w) (he : w.1 = 0) (y : Point 2) :
    I w y = 0 := by
  let q := F.around T.fine w y
  have hv : q.2.val^3 • I w y = 0 := A.vacuum hw he q (around_power ..)
  rw [← inv_smul_smul₀ (pow_pos q.2.property 3).ne' (I w y),hv,smul_zero]

include hx hb hr hc in
theorem source_bound (μ : Module.Dual ℝ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w y, Proper F w → Avoids F T w y →
      Acceleration.Start.Transfer.amount t.a w * |μ (I w y)| ≤ ((F.around T.fine w y).2.val^3)⁻¹ *
        (C * paddedPrice G η w (F.around T.fine w y)) := by
  obtain ⟨C,hC,h⟩ := Estimate.place_bound D M π z t η hx hb hr hc A.fit S μ
  refine ⟨C,hC,fun w y hw hy => ?_⟩
  let q := F.around T.fine w y
  have he : (q.2.val^3)⁻¹ • atPlace η (t.down ∘ x) D M π z S.density (w,q) = I w y :=
    Physical.normalized A (A.ample.around A.fit A.placement hw hy)
  have hp := inv_pos.mpr (pow_pos q.2.property 3)
  rw [← he,map_smul,smul_eq_mul,abs_mul,abs_of_pos hp,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((h w q hw.legal).trans_eq ?_) hp.le
  rw [paddedPrice,Slot.price,zero_mul,Real.exp_zero,hr]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
