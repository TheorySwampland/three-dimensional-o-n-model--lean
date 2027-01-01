module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Restore
import Mathlib.Tactic.Linarith

/-! Telescope the field to finite-letter approximation once for each factor, before taking the scale limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset Filter MeasureTheory Reference Reflect.Readout
open Frontier (Bounded reading bounded_reading moment)
open Recovery.Strong.Magnetic (info info_le)
open QFTInfra.Foundation (Point)
open Division (Space Coupled Moments Restores letters center Covers pull restore Close)
open scoped Classical Topology

variable {Ω I : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {X Y : I → Ω → ℝ} {S : Finset I} {ε : ℝ}

omit [IsFiniteMeasure ν] in
theorem reading_sub (hx : ∀ i, Bounded (X i)) (hy : ∀ i, Bounded (Y i))
    (S : Finset I) (x : Ω) :
    reading S X x ≤ reading S Y x + ∑ i ∈ S, |X i x - Y i x| := by
  induction S using Finset.induction_on with
  | empty => simp [reading]
  | @insert i S hi ih =>
    have hp := (bounded_reading (I := S) fun i _ => hx i)
    rw [Frontier.reading_insert hi,Frontier.reading_insert hi,sum_insert hi]
    have ha := mul_le_mul_of_nonneg_right (le_abs_self (X i x - Y i x)) (hp.lower x)
    have hb := mul_le_of_le_one_right (abs_nonneg (X i x - Y i x)) (hp.upper x)
    have hc := mul_le_mul_of_nonneg_left ih ((hy i).lower x)
    have hd := mul_le_of_le_one_left (sum_nonneg (s := S) (fun i _ => abs_nonneg (X i x-Y i x)))
      ((hy i).upper x)
    linarith only [ha,hb,hc,hd]

theorem moment_sub (hx : ∀ i, Bounded (X i)) (hy : ∀ i, Bounded (Y i))
    (he : ∀ i, (∫ x, |X i x - Y i x| ∂ν) ≤ ε) (S : Finset I) :
    moment ν X S ≤ moment ν Y S + (S.card:ℝ)*ε := by
  have hi : ∀ i ∈ S, Integrable (fun x => |X i x - Y i x|) ν :=
    fun i _ => (((hx i).integrable ν).sub ((hy i).integrable ν)).abs
  have hu := (bounded_reading (I := S) fun i _ => hy i).integrable ν
  have hv := (bounded_reading (I := S) fun i _ => hx i).integrable ν
  have hw := integral_finsetSum S hi
  have hh : Integrable (fun x => reading S Y x + ∑ i ∈ S, |X i x - Y i x|) ν :=
    hu.add (integrable_finsetSum S hi)
  have ht := integral_mono hv hh (reading_sub hx hy S)
  rw [integral_add hu (integrable_finsetSum S hi),hw] at ht
  exact ht.trans (add_le_add le_rfl ((sum_le_sum (fun i _ => he i)).trans_eq
    (by rw [sum_const,nsmul_eq_mul])))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
