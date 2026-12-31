module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Fee
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The local cone and the three integrated prices required by a
microscopic paired redraw, with a single common threshold. -/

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

variable {c : Chart A L m R u n t ℓ}

variable {d : ℕ} {q : Table (Word A m)} {v : Site} {C E : ℝ}
    {P : Site → Word (Word A m) R → ℝ}

theorem Predicted.costs (h : c.Predicted (q v R) P M E)
    (hd : 64*ℓ^4 ≤ d) (hu : r+2*d ≤ u) (hw : n+d ≤ R)
    (ht : t ≤ combine u m) (hM : 0 ≤ M) (hr : combine r m+t ≤ combine u m)
    (hp : ∀ i ∈ box n, ∀ x y, (∀ j ∈ Trace.window d i, Carrier.extend x j = Carrier.extend y j) →
      P i x = P i y) (hc : expense m u n ℓ M E ≤ C) :
    (c.redraw r ht hM).Costs q v P d u C := by
  have hn : 0 ≤ E := h.nonneg
  have hb : 0 ≤ pieces m n ℓ := by unfold pieces; positivity
  refine ⟨hu,fun i hi => c.local_fee hd (Reflect.Trial.window_box hi hw) ht hM r P (hp i hi),
    fun i hi => (h.left_fee (r := r) ht hM hi).trans hc,fun i hi => ?_,?_⟩
  · refine (h.original_fee (r := r) ht hM hi).trans (le_trans ?_ hc)
    unfold expense
    exact le_add_of_nonneg_right (by positivity)
  · refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (c.calibration_le hM ht hr z) (h.original z)).trans (h.toJoint.delay_bound.trans ?_)
    refine le_trans ?_ hc
    unfold expense
    have ha : 0 ≤ 2*((box (combine u m)).card*E) := by positivity
    exact (le_mul_of_one_le_left ha (le_add_of_nonneg_left hM)).trans
      (le_add_of_nonneg_left (by positivity))

end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end
