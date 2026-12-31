module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Gauge
import Mathlib.Tactic.FieldSimp

/-! Neither calibration pair has a mark. The weighted table therefore
has the original magnetic factor at the reference law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow Network.Flow.Slot
open Eliminate (low)

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)

theorem pair (i : Fin 2) :
    couples X.o η X.base i =
      (if i = 0 then X.F.ends.unit else X.F.finer X.F.long * X.F.ends.unit).val^Δ *
        X.F.ends.unit.val^Δ := by
  have he := (sampled_entry η (X.F.couples X.o X.F.long) rfl).self_of_nhds i
  refine he.trans ?_
  rw [X.F.put_slice,X.stable η]
  have hz : count (X.F.gaugePair X.F.long i).2 = 0 :=
    Finset.sum_eq_zero fun j _ => Frame.couple_plain _ _ j
  refine (X.F.scale_read X.o (X.F.gaugePair X.F.long) .of_discrete (fun _ => 1)
    measurable_const (weight X.m.a _) i (by rw [abs_one,one_mul]; exact X.valid.paid.long i)).trans ?_
  rw [one_mul,weight,hz,pow_zero,one_mul]
  exact Frame.gaugePair_value X.valid.fit X.valid.sound X.valid.geometry.pair _ _

theorem gauge : Gauge X.o η Δ := by
  have hn : couples X.o η X.base 1 ≠ 0 := by
    rw [X.pair]
    exact (mul_pos (Real.rpow_pos_of_pos (Subtype.property _) _) (Real.rpow_pos_of_pos
      X.F.ends.unit.property _)).ne'
  constructor
  · have ha (i : Fin 2) : AnalyticAt ℝ (fun x => couples X.o η x i) X.base :=
      ((Table.eval i).analyticAt _).comp (couples_analytic X.o η)
    exact (ha 0).div (ha 1) hn
  change factor X.o η X.base = _
  rw [factor,X.pair,X.pair,ite_eq_left rfl,ite_eq_right (by decide : (1:Fin 2) ≠ 0)]
  have hu := Real.rpow_pos_of_pos X.F.ends.unit.property Δ
  have hb := pow_pos X.F.period_pos X.F.long
  have he := Real.rpow_pos_of_pos hb Δ
  rw [spacing_mul,Real.mul_rpow (X.F.finer _).property.le X.F.ends.unit.property.le]
  change _ / (((X.F.period^X.F.long)⁻¹)^Δ * _ * _) = (X.F.period^X.F.long)^Δ
  rw [Real.inv_rpow hb.le]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
