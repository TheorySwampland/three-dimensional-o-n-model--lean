module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Centering and invariant projection are linear. Each increment of the final prediction is charged by a single annular observable in the smaller tilted field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)
open Source.Tail
open Source.Tail.Center (Window screen extra)
open Gap.Infinity (reduced reduced_bounded reduced_support reduced_invariant reduced_price reduced_mean)

variable {F : Frame} {f : Point 2 → ℝ} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B C D J K M P R p k w : ℝ}
    {n d : ℕ}

theorem reduced_add (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y) :
    reduced ν (X+Y) = reduced ν X + reduced ν Y := by
  have he := internalAverage_linear hx hy 1 1
  simp only [one_smul] at he
  funext σ
  simp only [reduced,he,Mesh.Grid.centered,Pi.add_apply,
    integral_add (hx.internalAverage.integrable ν) (hy.internalAverage.integrable ν)]
  abel

def response (F : Frame) (f : Point 2 → ℝ) (R k : ℝ) :=
  prediction (reduced F.ν (F.weight (F.removed k 0 f))) (Count.inner (exp F.t) R)

theorem difference (hr : 0 < F.ρ) (hf : CompactSource f) (k w : ℝ) :
    F.weight (F.removed w 0 f) = F.weight (F.removed k 0 f) +
      extra F f k w * F.weight (F.removed k 0 f) := by
  have he : F.band k w 0 f = F.removed w 0 f-F.removed k 0 f := by
    unfold Frame.band Frame.blank
    abel
  funext σ
  have hv : F.weight (F.band k w 0 f) σ * F.weight (F.removed k 0 f) σ =
      F.weight (F.removed w 0 f) σ := by
    rw [he,Frame.weight,Frame.weight,Frame.weight,
      Frame.field_sub hr (hf.removed F w 0).integrable (hf.removed F k 0).integrable,
      Pi.sub_apply,← exp_add,sub_add_cancel]
  simp only [extra,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
  rw [← hv]
  ring

variable (h : Setup F f A B C D J R p n d)
include h

theorem Setup.increment (hk : A ≤ k) (hr : k ≤ R/J) (hw : w ∈ Icc k (2*k)) :
    |response F f R w - response F f R k| ≤
      C * 20000^p * k^p * R^(-p) * (D * (A*k^(-5/4:ℝ))) * budget F f J R := by
  have hh := h.band hk hw
  have hx := Frame.covered_weight h.setting.smooth.1 (h.source.toCompactSource.removed F k 0)
  have hy : IsBoundedObservable (extra F f k w * F.weight (F.removed k 0 f)) := hh.bounded.mul hx
  rw [response,response,difference h.setting.smooth.1 h.source.toCompactSource k w,
    reduced_add F.ν hx hy]
  exact (abs_prediction_add_sub_le (reduced_bounded _ hx).1 (reduced_bounded _ hy) _).trans
    (h.transfer (h.unit.trans hk) hr hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel
end
