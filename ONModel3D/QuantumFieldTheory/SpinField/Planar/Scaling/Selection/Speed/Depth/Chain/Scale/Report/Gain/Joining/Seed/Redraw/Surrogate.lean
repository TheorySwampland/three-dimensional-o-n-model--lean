module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Redraw.Offset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound the capped loss and the first moment of the bounded
substitute separately. No absolute moment of the true score is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open Finset MeasureTheory Reference
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Word)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (excess excess_mean loss_nonneg loss_test clip_test)
open Real (exp log)
open scoped Classical


variable {A Ω : Type} [Nonempty A] [MeasurableSpace Ω] {r R n : ℕ} {M : ℝ}

namespace Redraw

open Reflect.Trial (loss_sum_mean loss_sub clip_loss clip_distance)

variable (w : Redraw A Ω r n R M) (x z : Word A R)

theorem surrogate_test (hM : 0 ≤ size n M) : Test (w.surrogate x z) (2*size n M) := by
  refine ⟨(w.sum_test x).1.sub (w.offset_test z hM).1,fun ω => ?_⟩
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add ((w.sum_test x).2 ω) ((w.offset_test z hM).2 ω))

variable {x z}

theorem surrogate_loss (hM : 0 ≤ size n M) (hx : agrees r x z) :
    (∫ ω, Reflect.Trial.loss (w.exponent x z ω - w.surrogate x z ω) ∂(w.draw x z).toMeasure) ≤
      w.fault (w.draw x z) x + (w.fault (w.post z) z + w.calibration z) := by
  let ρ := (w.draw x z).toMeasure
  let Y (ω : Ω) := ∑ i ∈ box n, w.defect i x ω
  have hm : Measurable Y := Finset.measurable_fun_sum _ fun i hi => w.measured i hi x
  have hu := (loss_test hm).integrable ρ
  have hv := (w.clipping_test z hM).integrable ρ
  have ho : (∫ ω, w.clipping z ω ∂ρ) = ∫ ω, w.clipping z ω ∂(w.post z).toMeasure :=
    w.retain x z hx (fun c => Reflect.Trial.loss (c - clip (size n M) c)) 1 (w.clipping_test z hM)
  refine le_trans ?_ (add_le_add (loss_sum_mean (ρ := ρ) (box n)
    (fun i => w.defect i x) (fun i hi => w.measured i hi x)) (ho.le.trans (w.clipping_mean z)))
  rw [← integral_add hu hv]
  refine integral_mono_of_nonneg (.of_forall fun _ => loss_nonneg _) (hu.add hv) (.of_forall fun ω => ?_)
  have he : w.exponent x z ω - w.surrogate x z ω =
      Y ω - (w.offset z ω - clip (size n M) (w.offset z ω)) := by
    unfold exponent surrogate Y
    ring
  exact (congrArg Reflect.Trial.loss he).le.trans (loss_sub _ _)

variable (P : Site → Word A R → ℝ)

theorem fee_nonneg (i : Site) (ρ : ProbabilityMeasure Ω) (x : Word A R) :
    0 ≤ w.fee P i ρ x :=
  add_nonneg (abs_nonneg _) (integral_nonneg fun _ => loss_nonneg _)

theorem total_nonneg (ρ : ProbabilityMeasure Ω) (x : Word A R) :
    0 ≤ w.total P ρ x := sum_nonneg fun i _ => w.fee_nonneg P i ρ x

theorem fault_le (ρ : ProbabilityMeasure Ω) (x : Word A R) : w.fault ρ x ≤ w.total P ρ x :=
  sum_le_sum fun _ _ => le_add_of_nonneg_left (abs_nonneg _)

theorem estimate (ρ : ProbabilityMeasure Ω) (x : Word A R) :
    |(∫ ω, w.sum x ω ∂ρ.toMeasure) - ∑ i ∈ box n, P i x| ≤ w.total P ρ x := by
  unfold sum
  rw [integral_finsetSum _ (fun i hi => (w.tested i hi x).integrable _),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  exact le_add_of_nonneg_right (integral_nonneg fun _ => loss_nonneg _)

theorem surrogate_mean (hM : 1 ≤ size n M) (hx : agrees r x z) :
    |(∫ ω, w.surrogate x z ω ∂(w.draw x z).toMeasure) -
      ((∑ i ∈ box n, P i x) - ∑ i ∈ box n, P i z)| ≤
      w.total P (w.draw x z) x + (2*size n M*(w.total P (w.post z) z + w.calibration z) +
        w.total P (w.post z) z) := by
  have hn := zero_le_one.trans hM
  have ho := w.retain x z hx (clip (size n M)) _ (w.offset_test z hn)
  unfold surrogate
  rw [integral_sub ((w.sum_test x).integrable _) ((w.offset_test z hn).integrable _),
    ho,sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add (w.estimate P _ _) ?_)
  refine (abs_sub_le _ (∫ ω, w.sum z ω ∂(w.post z).toMeasure) _).trans
    (add_le_add ((w.offset_gap z hM).trans ?_) (w.estimate P _ _))
  exact mul_le_mul_of_nonneg_left (add_le_add (w.fault_le P _ _) le_rfl) (by positivity)

end Redraw
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
