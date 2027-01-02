module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin.Zero
import Mathlib.Tactic.Ring

/-! At first order the price of the fixed sites cancels. Only the discrepancy in the marked derivative and its matching vacuum subtraction remain. -/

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

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem first {D B P Q f : ℂ → ℂ} {c : ℂ}
    (ha : D 0 = 1) (hb : B 0 = 1) (hp : P 0 = c) (hq : Q 0 = c) (hf : f 0 = 1)
    (hA : AnalyticAt ℂ D 0) (hB : AnalyticAt ℂ B 0)
    (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q 0) (hF : AnalyticAt ℂ f 0) :
    coeff (fun z => f z * (P z / D z - Q z / B z)) 1 =
      coeff P 1 - coeff Q 1 - c * (coeff D 1 - coeff B 1) := by
  have h₁ := hP.differentiableAt.hasDerivAt.div hA.differentiableAt.hasDerivAt
    (ha.trans_ne one_ne_zero)
  have h₂ := hQ.differentiableAt.hasDerivAt.div hB.differentiableAt.hasDerivAt
    (hb.trans_ne one_ne_zero)
  have he := (hF.differentiableAt.hasDerivAt.mul (h₁.sub h₂)).deriv
  simp only [coeff,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,inv_one,one_mul]
  change deriv (f * (P / D - Q / B)) 0 = _
  rw [he]
  simp only [Pi.div_apply,Pi.sub_apply,ha,hb,hp,hq,hf]
  ring

theorem gap_first (hM : M ⊆ T.zone) (p : ↥M → A) (hd : T.Disk δ K)
    (hg : Reversal.Local 0 T.zone G) (hl : Reversal.Local 0 T.zone (L p))
    (h₀ : total T.zone G 0 = 1) (he : total T.zone (L p) 0 = ↑(entries T.base M p)) :
    coeff (gap T G L p) 1 =
      coeff (conditioned T M p) 1 - coeff (total T.zone (L p)) 1 -
        ↑(entries T.base M p) * (coeff T.partition 1 - coeff (total T.zone G) 1) := by
  have hz : (0:ℂ) ∈ ball 0 δ := mem_ball_self hd.pos
  exact first T.partition_zero h₀ (conditioned_zero T hM p) he
    (show touch T M p 0 = 1 by simp [touch,T.zero])
    (Reversal.Normalize.partition_regular T hd hz) (total_regular hg)
    (conditioned_regular T p) (total_regular hl) (Reversal.Monomial.touch_analytic T hd hz p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin
end
