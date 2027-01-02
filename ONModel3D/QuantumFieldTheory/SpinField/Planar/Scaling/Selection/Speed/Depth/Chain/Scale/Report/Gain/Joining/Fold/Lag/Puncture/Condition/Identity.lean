module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Forecast
import Mathlib.Tactic.Ring

/-! Keep an additional weight depending on the gate itself. This accounts for the marked marginal and the exterior product without enlarging either side of the annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    (Q : Model Ω) (T : Kernel Ω Y) (P : Kernel Ω I) (V : Kernel Ω J)

def discrepancy (z : Y × I × J) :=
  gap (Q.charge (joint T P V) z) (Q.independent T P V z)
    (Q.tilt (joint T P V) z) (Q.tilt T z.1)
    (Q.tilt (T.join P) (z.1,z.2.1)) (Q.tilt (T.join V) (z.1,z.2.2))

omit [Fintype Ω] in
theorem three (e : Y → Direction) (f : I → Direction) (g : J → Direction) :
    report T e * report P f * report V g =
      report (joint T P V) (fun z => e z.1 * f z.2.1 * g z.2.2) := by
  rw [report_mul,report_mul]
  funext a
  simp only [report,Fintype.sum_prod_type,Kernel.join,joint]

def difference (e : Y → Direction) (F G : Ω → Direction) :=
  Q.law (report T e * F * G) - Q.law (report T (e * forecast Q T F) * G)

theorem identity (e : Y → Direction) (f : I → Direction) (g : J → Direction) :
    difference Q T e (report P f) (report V g) =
    ∑ z, discrepancy Q T P V z * (e z.1 * f z.2.1 * g z.2.2) := by
  rw [difference,three,report_mul,Q.measured,Q.measured]
  simp only [Fintype.sum_prod_type]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_comm,← sum_sub_distrib,sum_comm (f := fun i j =>
    discrepancy Q T P V (o,i,j) * (e o * f i * g j))]
  refine sum_congr rfl fun t _ => ?_
  rw [Pi.mul_apply,forecast_report,mul_sum,sum_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [discrepancy,gap,Model.independent,Model.conditional,mul_div_assoc,map_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition
end
