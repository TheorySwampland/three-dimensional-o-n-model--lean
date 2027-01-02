module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Sampled

/-! The normalized discrepancy for one assignment includes the prices of the fixed letters before any recombination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin

open MeasureTheory Filter Finset Reference
open Reflect.Readout (Reads)
open scoped Classical Topology
open Metric Real
open Reversal.Monomial (touch conditioned)
open Reversal.Normalize (total total_regular numerator)
open Translation.Attach (sheet)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {M V : Finset Site} (T : Tilt A) {f : Test A} {s K δ : ℝ}
    (G : ℂ → Finset Site → ℂ)
    (L : (↥M → A) → ℂ → Finset Site → ℂ)

set_option maxHeartbeats 700000

def gap (p : ↥M → A) (z : ℂ) : ℂ :=
  touch T M p z * (conditioned T M p z / T.partition z - total T.zone (L p) z / total T.zone G z)

omit [MeasurableSingletonClass A] in
theorem conditioned_regular (p : ↥M → A) :
    AnalyticAt ℂ (conditioned T M p) 0 := by
  unfold conditioned
  refine analyticAt_fun_sum _ fun x _ => analyticAt_const.mul ?_
  simp only [sheet,Finset.prod_apply,Pi.add_apply,Pi.one_apply]
  refine analyticAt_fun_prod _ fun i hi => analyticAt_const.add ?_
  simp only [Translation.Vacuum.initial,dite_eq_left (mem_sdiff.mp hi).1]
  exact T.analytic _ _

theorem analytic (hd : T.Disk δ K) (p : ↥M → A)
    (hg : Reversal.Local 0 T.zone G)
    (hl : Reversal.Local 0 T.zone (L p)) (h₀ : total T.zone G 0 ≠ 0) :
    AnalyticAt ℂ (gap T G L p) 0 := by
  have hz := mem_ball_self (x := (0:ℂ)) hd.pos
  exact (Reversal.Monomial.touch_analytic T hd hz p).mul
    (((conditioned_regular T p).div (Reversal.Normalize.partition_regular T hd hz)
      (T.partition_zero.trans_ne one_ne_zero)).sub
      ((total_regular hl).div (total_regular hg) h₀))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin
end
