module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Redraw.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the diagonal, calibration controls the exterior offset. The
exterior has the same law for every redraw from the right word. -/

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

theorem sum_test : Test (w.sum x) (size n M) := by
  refine ⟨Finset.measurable_fun_sum _ fun i hi => (w.tested i hi x).1,fun ω => ?_⟩
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ M
    fun i hi => (w.tested i hi x).2 ω).trans_eq (nsmul_eq_mul _ _))

theorem exp_measurable : Measurable (w.exponent x z) :=
  ((w.sum_test x).1.add (Finset.measurable_fun_sum _ fun i hi => w.measured i hi x)).sub (w.outside z)

theorem offset_test (hM : 0 ≤ size n M) :
    Test (fun ω => clip (size n M) (w.offset z ω)) (size n M) :=
  clip_test hM (w.outside z)

theorem clipping_test (hM : 0 ≤ size n M) : Test (w.clipping z) 1 :=
  loss_test ((w.outside z).sub (w.offset_test z hM).1)

theorem raw_mean :
    (∫ ω, Reflect.Trial.loss (w.offset z ω - w.sum z ω) ∂(w.post z).toMeasure) ≤ w.fault (w.post z) z + w.calibration z := by
  let Y (ω : Ω) := ∑ i ∈ box n, w.defect i z ω
  have hm : Measurable Y := Finset.measurable_fun_sum _ fun i hi => w.measured i hi z
  have hu := (loss_test hm).integrable (w.post z).toMeasure
  have hv := (loss_test (w.exp_measurable z z)).integrable (w.post z).toMeasure
  refine le_trans ?_ (add_le_add (loss_sum_mean (ρ := (w.post z).toMeasure) (box n)
    (fun i => w.defect i z) (fun i hi => w.measured i hi z)) (le_refl (w.calibration z)))
  unfold calibration
  rw [← integral_add hu hv]
  refine integral_mono_of_nonneg (.of_forall fun _ => loss_nonneg _) (hu.add hv) (.of_forall fun ω => ?_)
  have he : w.offset z ω - w.sum z ω = Y ω - w.exponent z z ω := by
    unfold exponent Y
    ring
  dsimp only
  rw [he]
  exact loss_sub _ _

theorem clipping_mean :
    (∫ ω, w.clipping z ω ∂(w.post z).toMeasure) ≤ w.fault (w.post z) z + w.calibration z := by
  refine le_trans ?_ (w.raw_mean z)
  exact integral_mono_of_nonneg (.of_forall fun _ => loss_nonneg _)
    ((loss_test ((w.outside z).sub (w.sum_test z).1)).integrable _)
    (.of_forall fun ω => clip_loss ((w.sum_test z).2 ω) _)

theorem offset_gap (hM : 1 ≤ size n M) :
    |(∫ ω, clip (size n M) (w.offset z ω) ∂(w.post z).toMeasure) -
      (∫ ω, w.sum z ω ∂(w.post z).toMeasure)| ≤
      2*size n M*(w.fault (w.post z) z + w.calibration z) := by
  let ρ := (w.post z).toMeasure
  have hn := zero_le_one.trans hM
  rw [← integral_sub ((w.offset_test z hn).integrable _) ((w.sum_test z).integrable _)]
  refine abs_integral_le_integral_abs.trans ?_
  let F (ω : Ω) := Reflect.Trial.loss (w.offset z ω - w.sum z ω)
  have hi : Integrable F ρ := (loss_test ((w.outside z).sub (w.sum_test z).1)).integrable _
  refine le_trans (b := ∫ ω, 2*size n M * F ω ∂ρ)
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hi.const_mul _)
      (.of_forall fun ω => clip_distance hM ((w.sum_test z).2 ω) _)) ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (w.raw_mean z) (by positivity)

end Redraw
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
