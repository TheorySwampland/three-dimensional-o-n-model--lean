module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Deviation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Redraw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pay all three losses using one weighted angular sample, before
averaging over any pair of records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

open Recovery.Layer.Band.Tree (combine child)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (rungAt rungAt_test clip_test)
open Real (exp)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L m R u n t ℓ r : ℕ} {M : ℝ}

namespace Chart

variable (c : Chart A L m R u n t ℓ)

open Reflect.Trial (stepRatio future step_error_test score_loss loss_test loss_nonneg loss_sum_mean
  sum_increments)
open Critical.Cut (box_subset)

def posterior (x : Word (Word A m) R) := c.exterior.post (flat x)

structure Joint (c : Chart A L m R u n t ℓ) (q : Word (Word A m) R → ℝ) (E : ℝ) : Prop where
  nonneg : 0 ≤ E
  original : ∀ x, 0 ≤ q x
  average : ∀ {F : Word A (combine R m) × Ω → ℝ} {B : ℝ}, Stress.Fixed.Gap.Report.Test F B →
    (∫ y, F y ∂c.μ.toMeasure) = ∑ x, q x * ∫ σ, F (flat x,σ) ∂(c.posterior x).toMeasure
  accurate : AccurateAt c.P c.μ.toMeasure (combine u m) t (combine n m) E
  truncates : TruncatesAt c.P c.μ.toMeasure t (combine n m) E
  short : 2*t ≤ ℓ

def stepFee (i : Site) (x : Word (Word A m) R) :=
  ∫ σ, |stepRatio c.P c.μ.toMeasure t (future (combine R m) (combine u m) t i)
    i (flat x) (flat x) σ - 1| ∂(c.posterior x).toMeasure

def delay (x : Word (Word A m) R) := 2 * ∑ i ∈ box (combine u m), c.stepFee i x

theorem delay_nonneg (x : Word (Word A m) R) : 0 ≤ c.delay x :=
  mul_nonneg zero_le_two (sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)

theorem deviation_le (x : Word (Word A m) R) :
    c.exterior.deviation c.μ.toMeasure t (flat x) ≤ c.delay x :=
  c.exterior.stage_deviation c.free c.reported _ c.upper _ _

theorem calibration_le (hM : 0 ≤ M) (ht : t ≤ combine u m) (hr : combine r m+t ≤ combine u m)
    (x : Word (Word A m) R) : (c.redraw r ht hM).calibration x ≤ c.delay x := by
  let V i := future (combine R m) (combine u m) t i
  let F (i : Site) (σ : Ω) := Angle.reading c.P c.μ.toMeasure (combine u m) t i (flat x) σ -
    Reflect.Trial.increment c.P (Carrier.extend (flat x)) (V i) i σ
  have hm (i : Site) (_ : i ∈ box (combine u m)) : Measurable (F i) :=
    (Reflect.Trial.stepScore_measurable c.reported c.μ.toMeasure t (V i) i (flat x)).sub
      ((measurable_load c.P _ _).sub (measurable_load c.P _ _))
  have he (σ : Ω) : (c.redraw r ht hM).exponent x x σ = ∑ i ∈ box (combine u m), F i σ := by
    rw [c.exponent_eq hM ht hr (show agrees r x x from fun _ _ => rfl),sub_self,add_zero]
    simp only [F,V,sum_sub_distrib,sum_increments c.P c.upper t,base]
  unfold Redraw.calibration
  simp_rw [he]
  refine (loss_sum_mean (ρ := (c.posterior x).toMeasure) _ F hm).trans ?_
  rw [delay,mul_sum]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨_,hb⟩ := Reflect.Trial.stepRatio_bounds c.reported c.μ.toMeasure t (V i) i
  have hi := (((hb (flat x) (flat x)).1.integrable (c.posterior x).toMeasure).sub
    (integrable_const 1)).abs
  unfold stepFee
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _ => loss_nonneg _) (hi.const_mul 2)
    (.of_forall fun σ => score_loss c.reported c.μ.toMeasure t (V i) i (flat x) σ)

variable {c} {q : Word (Word A m) R → ℝ} {E : ℝ}

theorem Joint.delay_bound (h : c.Joint q E) :
    ∑ x, q x * c.delay x ≤ 2 * ((box (combine u m)).card * E) := by
  have he (i : Site) (hi : i ∈ box (combine u m)) : ∑ x, q x * c.stepFee i x ≤ E := by
    obtain ⟨_,hb⟩ := step_error_test c.reported c.μ.toMeasure t
      (future (combine R m) (combine u m) t i) i
    exact (h.average hb).symm.trans_le (h.accurate i (box_subset
      (show combine u m ≤ combine n m by have := c.room; omega) hi))
  have ha (x) : q x * c.delay x = 2 * ∑ i ∈ box (combine u m), q x * c.stepFee i x := by
    rw [delay,← mul_sum,mul_left_comm]
  simp only [ha]
  rw [← mul_sum,sum_comm]
  exact mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ _ he).trans_eq
    (nsmul_eq_mul _ _)) zero_le_two

end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end
